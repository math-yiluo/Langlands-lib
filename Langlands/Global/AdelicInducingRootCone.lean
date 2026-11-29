import Langlands.Global.AdelicNestedExponentRestriction
import Langlands.Global.AdelicGroupParabolicSpectrumReduction
import Langlands.Global.AdelicRelativeExponentAxis
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Relative split-ray tests for the inducing root cone -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Axes(" I ", " Q ")" =>
  {α : characterLattice fam.T // α ∈ Subtype.val I ∧ α ∉ Subtype.val Q}
local notation "Param(" Q ")" => ComplexCharacterParameter F (fam.P Q)
local notation "split(" Q ")" => (fam.a Q ≫ fam.l Q)

/-- A normalized character parameter on the smaller split component is a
nonpositive combination of inducing Levi simple roots if it vanishes on
the outer split component and has norm at most one on each relative axis. -/
def InducingRootConeStatement : Prop :=
  ∀ (I Q : Idx) (hQI : Q ≤ I) (mu : Param(Q)),
    fam.nestedExponentRestrict hQI mu = 0 →
    ∀ s : Axes(I, Q) → intrinsicSubgroup F (fam.A Q),
      (∀ i, 0 < characterLog F (fam.A Q).toGrp (s i).val (fam.f Q ≫ i.val)) →
      (∀ i j, i ≠ j → characterLog F (fam.A Q).toGrp (s i).val (fam.f Q ≫ j.val) = 0) →
      (∀ i, ‖parameterPower F (fam.P Q) mu
        (positivePointMap F (fam.P Q) (fam.A Q) split(Q) (s i))‖ ≤ 1) →
      ∃ (m : ℕ) (α : Fin m → characterLattice fam.T) (c : Fin m → ℝ),
        (∀ i, α i ∈ I.val) ∧ (∀ i, c i ≤ 0) ∧
        parameterRealPart F (fam.A Q).toGrp (parameterRestrict split(Q) mu) =
          ∑ i, c i ⊗ₜ[ℤ] (fam.f Q ≫ α i)

set_option maxHeartbeats 3500000 in
theorem inducingRootCone : fam.InducingRootConeStatement := by
  classical
  intro I Q hQI mu hCentre s hDiag hOff hBound
  let D := Axes(I, Q)
  let A := (fam.A Q).toGrp
  have hAQ : IsSplitTorus A := (fam.isCompatible Q).splitComponent.1.1.1
  let : Module.Free ℤ (rationalCharacters A) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hAQ).1
  have hF : {α : characterLattice fam.T | α ∈ I.val ∧ α ∉ Q.val}.Finite :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).subset
      (fun _ h => I.property h.1)
  let : Fintype D := hF.fintype
  let root (i : D) : rationalCharacters A := fam.f Q ≫ i.val
  let v (i : D) := characterLog F A (s i).val
  let value (i : D) := v i (root i)
  let x := parameterRealPart F A (parameterRestrict split(Q) mu)
  let L := realParameterPairing F A x
  let c (i : D) := L (v i) / value i
  have hc (i : D) : c i ≤ 0 := by
    have hx := hBound i
    change ‖parameterPower F (fam.P Q) mu (map F A (fam.P Q) split(Q) (s i).val)‖ ≤ 1 at hx
    rw [← parameterPower_pullback, parameterPower, Complex.norm_exp, complexParameterPairing_re] at hx
    have h : Real.exp (L (v i)) ≤ Real.exp 0 := by simpa only [Real.exp_zero] using hx
    exact div_nonpos_of_nonpos_of_nonneg (Real.exp_le_exp.mp h) (hDiag i).le
  let nested := CommGroupScheme.groupHom (fam.nestedSplitComponentHom hQI) ≫ split(Q)
  have hnested : parameterRestrict nested mu = 0 := by
    rw [← fam.parameterRestrict_nestedExponentRestrict hQI, hCentre, map_zero]
  have hAmbientNested : nested ≫ fam.p Q = split(I) ≫ fam.p I := by
    calc
      _ = (nested ≫ fam.nestedParabolicHom hQI) ≫ fam.p I := by
        simp only [Category.assoc, fam.nestedParabolicHom_comp]
      _ = _ := congrArg (fun j : (fam.A I).toGrp ⟶ fam.P I => j ≫ fam.p I)
        (by simpa only [nested, Category.assoc] using fam.nestedSplitComponentHom_parabolic_comp hQI)
  have hVanishing (H : RealCharacterDual F A) (hH : ∀ β ∈ I.val, H (fam.f Q ≫ β) = 0) :
      L H = 0 := by
    obtain ⟨u, hu, hLog⟩ := exists_characterLog_eq hAQ H
    let t := map F A fam.T.toGrp (CommGroupScheme.groupHom (fam.f Q)) u
    have ht : t ∈ intrinsicSubgroup F fam.T :=
      map_intrinsicSubgroup_le F (fam.A Q) fam.T (fam.f Q) ⟨u, hu, rfl⟩
    have hRoots (β : characterLattice fam.T) (hβ : β ∈ I.val) : Lie.characterValue β t = 1 := by
      apply characterValue_eq_one_of_characterLog_eq_zero ht
      change characterLog F fam.T.toGrp (map F A fam.T.toGrp
        (CommGroupScheme.groupHom (fam.f Q)) u) β = 0
      rw [characterLog_map]
      change characterLog F A u (fam.f Q ≫ β) = 0
      rw [hLog]
      exact hH β hβ
    obtain ⟨a, ha, hAmbient⟩ := positiveTorusSplitComponent F G fam I t ht hRoots
    obtain ⟨uI, _huI, hMapI⟩ := ha
    have hMapI' : map F (fam.A I).toGrp (fam.P I) split(I) uI = a := hMapI
    let : IsClosedImmersion (fam.p Q).hom.hom.left := fam.isClosedImmersion_p Q
    have he : map F A (fam.P Q) split(Q) u = map F (fam.A I).toGrp (fam.P Q) nested uI := by
      apply (isClosedEmbedding_map F (fam.P Q) G (fam.p Q)).injective
      rw [← map_comp_apply_of_hom (p := fam.p Q) split(Q),
        ← map_comp_apply_of_hom (p := fam.p Q) nested, hAmbientNested]
      calc
        _ = map F fam.T.toGrp G fam.i t := by
          rw [Category.assoc, ← (fam.isCompatible Q).factor_comp, map_comp_apply_of_hom]
        _ = map F (fam.P I) G (fam.p I) a := hAmbient.symm
        _ = _ := by rw [map_comp_apply_of_hom, hMapI']
    have hv : parameterPower F A (parameterRestrict split(Q) mu) u = 1 := by
      rw [parameterPower_pullback, he, ← parameterPower_pullback, hnested]
      simp [parameterPower]
    have h := congrArg norm hv
    rw [parameterPower, Complex.norm_exp, complexParameterPairing_re, hLog, norm_one,
      Real.exp_eq_one_iff] at h
    exact h
  have hSum : x = ∑ i : D, c i ⊗ₜ[ℤ] root i := by
    apply sub_eq_zero.mp
    apply realParameterPairing_left_eq_zero
    intro H
    let H' := H - ∑ i : D, (H (root i) / value i) • v i
    have hAxis (j : D) : H' (root j) = 0 := by
      change H (root j) - dualEval F A (root j) (∑ i : D, (H (root i) / value i) • v i) = 0
      rw [map_sum, Finset.sum_eq_single j]
      · change H (root j) - H (root j) / value j * value j = 0
        rw [div_mul_cancel₀ _ (hDiag j).ne', sub_self]
      · intro i _ hne
        change H (root i) / value i * v i (root j) = 0
        rw [hOff i j hne, mul_zero]
      · exact fun hj => (hj (Finset.mem_univ j)).elim
    have hH (β : characterLattice fam.T) (hβ : β ∈ I.val) : H' (fam.f Q ≫ β) = 0 := by
      by_cases hβQ : β ∈ Q.val
      · let rβ : rationalCharacters A := fam.f Q ≫ β
        have hz : rβ = 0 := fam.selectedRoot_restrict_splitComponent_eq_zero Q hβQ
        change H' rβ = 0
        rw [hz]
        exact (show rationalCharacters A →+ ℝ from H').map_zero
      · exact hAxis ⟨β, hβ, hβQ⟩
    have hz := hVanishing H' hH
    simp only [H', map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at hz
    rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero]
    change L H = ∑ i : D, realParameterPairing F A (c i ⊗ₜ[ℤ] root i) H
    rw [hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [realParameterPairing_tmul]
    dsimp only [c]
    ring
  let e := Fintype.equivFin D
  refine ⟨Fintype.card D, fun i => (e.symm i).val, c ∘ e.symm,
    fun i => (e.symm i).property.1, fun i => hc (e.symm i), ?_⟩
  exact hSum.trans (Equiv.sum_comp e.symm (fun i => c i ⊗ₜ[ℤ] root i)).symm

end Langlands.Global.StandardParabolicFamily
