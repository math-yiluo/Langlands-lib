import Langlands.Global.AdelicRelativeExponentAxis
import Langlands.Global.AdelicTruncationCentralCovariance
import Langlands.Global.AdelicCharacterParameterEquivalences
import Langlands.Global.AdelicEisensteinPositiveParametersProof
import Langlands.Global.AdelicPositiveTorusSplitComponentProof
import Langlands.Global.AdelicLocalFinitenessGroupData
import Langlands.Global.AdelicStandardFamilyPresentation

/-! # Detection of a nonunitary exponent by the omitted root rays -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

attribute [local instance] isClosedImmersion_p

local notation "P" => fam.P J
local notation "A₀" => fam.A J
local notation "R" => fam.relativeSimpleRoots J
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "iP" => (fam.a J ≫ fam.l J)
local notation "iT" => CommGroupScheme.groupHom (fam.f J)
local notation "xP" => map F (A₀).toGrp P iP
local notation "logA" => characterLog F (A₀).toGrp

/-- The omitted simple-root rays and the lifted ambient centre detect the real part
of a normalized parameter. Each ray has nonzero logarithm at its own root and
zero logarithm at the other omitted roots. A parameter with unit norm on the
ambient centre and norm at most one on the rays has strict norm below one on
some ray if its real part is nonzero. -/
def SiegelExponentRayDetectionStatement : Prop :=
  ∀ (b : R → intrinsicSubgroup F A₀),
    (∀ α, logA (b α).val (fam.f J ≫ α.val) ≠ 0) →
    (∀ α β : R, β ≠ α → logA (b α).val (fam.f J ≫ β.val) = 0) →
  ∀ lam : ComplexCharacterParameter F P,
    (∀ z : fam.positiveSplitComponent fam.top,
      ‖parameterPower F P lam (fam.splitLift (fam.le_top J) z).val‖ = 1) →
    (∀ α, ‖parameterPower F P lam (xP (b α).val)‖ ≤ 1) →
    parameterRealPart F P lam ≠ 0 →
    ∃ α, ‖parameterPower F P lam (xP (b α).val)‖ < 1

set_option maxHeartbeats 2400000 in
theorem siegelExponentRayDetection : fam.SiegelExponentRayDetectionStatement J := by
  classical
  intro b hMain hOff lam hCentre hLe hNon
  by_contra! hNo
  let LP : RealCharacterDual F P →ₗ[ℝ] ℝ :=
    realParameterPairing F P (parameterRealPart F P lam)
  let L := LP.comp (realCharacterDualMap F (A₀).toGrp P iP)
  have hEval (z : AdelicGroupPoints F (A₀).toGrp) :
      ‖parameterPower F P lam (xP z)‖ = Real.exp (L (logA z)) := by
    rw [parameterPower, Complex.norm_exp, complexParameterPairing_re, characterLog_map]
    rfl
  let v (α : R) := logA (b α).val
  have hLv (α : R) : L (v α) = 0 := by
    apply Real.exp_injective
    rw [Real.exp_zero]
    exact (hEval (b α).val).symm.trans (le_antisymm (hLe α) (hNo α))
  apply hNon
  apply (realParameterPairing_eq_zero_iff _).mp
  intro H
  let r := fam.standardPresentation J
  obtain ⟨x, hx⟩ := (eisensteinPositiveParameters F G P (fam.M J) A₀ (fam.p J)
    (fam.l J) (fam.a J) r).1 H
  change characterLog F P x.val = H at hx
  obtain ⟨z, _, hxz⟩ := x.property
  change xP z = x.val at hxz
  let l := logA z
  let c (α : R) := l (fam.f J ≫ α.val) / v α (fam.f J ≫ α.val)
  let y := l - ∑ α : R, c α • v α
  obtain ⟨z', hz', hLog⟩ := exists_characterLog_eq (fam.isSplitTorus_splitComponent J) y
  let t := map F (A₀).toGrp fam.T.toGrp iT z'
  have ht : t ∈ intrinsicSubgroup F fam.T :=
    map_intrinsicSubgroup_le F A₀ fam.T (fam.f J) ⟨z', hz', rfl⟩
  have hRoot (β : _) (hβ : β ∈ Δ) : Lie.characterValue β t = 1 := by
    apply Langlands.Global.characterValue_eq_one_of_characterLog_eq_zero ht
    have he : characterLog F fam.T.toGrp t β = logA z' (fam.f J ≫ β) := by
      rw [characterLog_map]
      rfl
    rw [he, hLog]
    by_cases hJ : β ∈ J.val
    · let yLattice : characterLattice A₀ →+ ℝ := y
      change yLattice (fam.f J ≫ β) = 0
      rw [fam.selectedRoot_restrict_splitComponent_eq_zero J hJ, map_zero]
    · let i : R := ⟨β, Finset.mem_filter.mpr
        ⟨(mem_simpleFinset fam.connectedReductive fam.maximalSplit).mpr hβ, hJ⟩⟩
      let e : RealCharacterDual F (A₀).toGrp →ₗ[ℝ] ℝ :=
        { toFun := fun u => u (fam.f J ≫ β)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      change e (l - ∑ α : R, c α • v α) = 0
      rw [map_sub, map_sum, Finset.sum_eq_single i]
      · rw [map_smul]
        change l (fam.f J ≫ i.val) - c i * v i (fam.f J ≫ i.val) = 0
        dsimp only [c]
        rw [div_mul_cancel₀ _ (hMain i), sub_self]
      · intro α _ hα
        rw [map_smul]
        change c α * v α (fam.f J ≫ i.val) = 0
        rw [hOff α i (Ne.symm hα), mul_zero]
      · simp
  obtain ⟨p, hp, hpt⟩ := positiveTorusSplitComponent F G fam fam.top t ht hRoot
  let u : fam.positiveSplitComponent fam.top := ⟨p, hp⟩
  have he : xP z' = (fam.splitLift (fam.le_top J) u).val := by
    apply (isClosedEmbedding_map F P G (fam.p J)).injective
    calc
      _ = map F (A₀).toGrp G (iP ≫ fam.p J) z' := (map_comp_apply_of_hom iP z').symm
      _ = map F (A₀).toGrp G (iT ≫ fam.i) z' := by rw [Category.assoc, (fam.isCompatible J).factor_comp]
      _ = map F fam.T.toGrp G fam.i t := map_comp_apply_of_hom iT z'
      _ = map F (fam.P fam.top) G (fam.p fam.top) u.val := hpt.symm
      _ = _ := (fam.map_splitLift (fam.le_top J) u).symm
  have hy : L y = 0 := by
    apply Real.exp_injective
    rw [Real.exp_zero, ← hLog, ← hEval, he]
    exact hCentre u
  have hl : L l = 0 := by
    simpa only [y, map_sub, map_sum, map_smul, hLv, smul_zero, Finset.sum_const_zero, sub_zero] using hy
  rw [← hx, ← hxz, characterLog_map]
  exact hl

end Langlands.Global.StandardParabolicFamily
