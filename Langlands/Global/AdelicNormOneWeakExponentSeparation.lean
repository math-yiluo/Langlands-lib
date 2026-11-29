import Langlands.Global.AdelicNormOneWeakConstantTerms
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Global.AdelicSplitComponentShifts
import Mathlib.Algebra.Module.Submodule.Union

/-! # Separating unitary exponents by one positive norm-one shift -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Pt[" J "]" => fam.positiveSplitComponent J
local notation "Param[" J "]" => ComplexCharacterParameter F (fam.P J)
local notation "Dual[" J "]" => RealCharacterDual F (fam.P J)
local notation "p[" J "]" => map F (fam.P J) G (fam.p J)

private def rootData (J : Idx) : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
  ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩

private theorem exists_log_eq_positiveSplitComponent (J : Idx) (H : Dual[J]) :
    ∃ a : Pt[J], characterLog F (fam.P J) a.val = H := by
  exact (eisensteinPositiveParameters F G (fam.P J) (fam.M J) (fam.A J)
    (fam.p J) (fam.l J) (fam.a J) (fam.rootData J)).1 H

private theorem exists_ambientLog_eq_topPositive (H : RealCharacterDual F G) :
    ∃ b : Pt[fam.top], characterLog F G (p[fam.top] b.val) = H := by
  let q := fam.p fam.top
  let : IsIso q := fam.isIso_topParabolic
  obtain ⟨b, hb⟩ := fam.exists_log_eq_positiveSplitComponent fam.top (realCharacterDualMap F G _ (inv q) H)
  refine ⟨b, ?_⟩
  change characterLog F G (map F _ G q b.val) = H
  rw [characterLog_map, hb, realCharacterDualMap_comp_apply, IsIso.inv_hom_id, realCharacterDualMap_id_apply]

variable (J : StandardIndex F G fam.i fam.ν)

/-- For a finite collection of normalized exponents whose characters are unitary
on the lifted ambient split centre, a single positive norm-one shift distinguishes
all nonunitary exponents by the norm of their raw character. -/
def NormOneWeakExponentSeparationStatement : Prop :=
  ∀ s : Finset Param[J],
    (∀ lam ∈ s, ∀ b : Pt[fam.top],
      ‖parameterPower F (fam.P J) lam (fam.splitLift (fam.le_top J) b).val‖ = 1) →
    ∃ a : Pt[J], p[J] a.val ∈ normOneSubgroup F G ∧
      ∀ lam ∈ s, parameterRealPart F (fam.P J) lam = 0 ↔
        ‖parameterPower F (fam.P J) (lam + halfModulusParameter F (fam.P J)) a.val‖ =
          ‖fam.halfModulus J a.val‖

set_option maxHeartbeats 2600000 in
theorem normOneWeakExponentSeparation : fam.NormOneWeakExponentSeparationStatement J := by
  classical
  intro s hC
  let R := realCharacterDualMap F (fam.P J) G (fam.p J)
  let W := R.ker
  let l (lam : Param[J]) := realParameterPairing F (fam.P J) (parameterRealPart F (fam.P J) lam)
  let : Module.Free ℤ (rationalCharacters (fam.P J)) := ((fam.rootData J).rationalCharacters_free_finite
    fam.connectedReductive).1
  let t := s.filter fun lam => parameterRealPart F (fam.P J) lam ≠ 0
  have hne (lam : t) : ∃ v : W, l lam.val v.val ≠ 0 := by
    obtain ⟨hmem, hnon⟩ := Finset.mem_filter.mp lam.property
    by_contra! hz
    apply hnon
    apply realParameterPairing_left_eq_zero
    intro H
    obtain ⟨a, ha⟩ := fam.exists_log_eq_positiveSplitComponent J H
    obtain ⟨b, hb⟩ := fam.exists_ambientLog_eq_topPositive (characterLog F G (p[J] a.val))
    let c := fam.splitLift (fam.le_top J) b
    let H₀ := characterLog F (fam.P J) c.val
    have hk : H - H₀ ∈ W := by
      apply LinearMap.mem_ker.mpr
      change R (H - characterLog F (fam.P J) c.val) = 0
      rw [map_sub, ← ha, ← characterLog_map, ← characterLog_map, show p[J] c.val = p[fam.top] b.val
        from fam.map_splitLift _ _, hb, sub_self]
    have hzero : l lam.val H₀ = 0 := by
      have he := hC lam.val hmem b
      change ‖parameterPower F (fam.P J) lam.val c.val‖ = 1 at he
      rw [parameterPower, Complex.norm_exp, complexParameterPairing_re, Real.exp_eq_one_iff] at he
      exact he
    have h := hz ⟨H - H₀, hk⟩
    change l lam.val (H - H₀) = 0 at h
    rwa [map_sub, hzero, sub_zero] at h
  let L (lam : t) : Module.Dual ℝ W := (l lam.val).comp W.subtype
  obtain ⟨H, hH⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists L hne
  obtain ⟨a, ha⟩ := fam.exists_log_eq_positiveSplitComponent J H.val
  refine ⟨a, ?_, fun lam hmem => ?_⟩
  · apply (characterLog_eq_zero_iff F G _).mp
    rw [characterLog_map, ha]
    exact H.property
  · have hmod : ‖fam.halfModulus J a.val‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
    have hmul : ‖parameterPower F (fam.P J) (lam + halfModulusParameter F (fam.P J)) a.val‖ =
        ‖parameterPower F (fam.P J) lam a.val‖ * ‖fam.halfModulus J a.val‖ := by
      rw [parameterPower_add, norm_mul]
      rfl
    rw [hmul]
    constructor
    · intro h
      rw [parameterPower, Complex.norm_exp, complexParameterPairing_re, h, map_zero,
        LinearMap.zero_apply, Real.exp_zero, one_mul]
    · intro h
      have he : ‖parameterPower F (fam.P J) lam a.val‖ = 1 :=
        mul_right_cancel₀ hmod (by simpa only [one_mul] using h)
      rw [parameterPower, Complex.norm_exp, complexParameterPairing_re, ha, Real.exp_eq_one_iff] at he
      by_contra hnon
      exact hH ⟨lam, Finset.mem_filter.mpr ⟨hmem, hnon⟩⟩ he

end Langlands.Global.StandardParabolicFamily
