import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketL2Pairing
import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationReduction

/-! # Linearity and norms of canonical classes of continuous forms

The canonical `L²` classes of continuous rational-invariant functions on `GL_{r+1}(𝔸)` form a
linear relation, and the squared norm of such a class is the integral of the squared modulus of
the function over the norm-one rational quotient. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  GeneralLinearGroupPoints Langlands.Global.RestrictionSplitCentre
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

local notation "G" => groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "V" => Lp ℂ 2 (canonicalMeasure F G)

private local instance canonicalClassGLAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin n) _

private local instance canonicalClassGLFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

theorem isCanonicalGeneralLinearFormClass_zero :
    IsCanonicalGeneralLinearFormClass F r (0 : V) 0 := by
  unfold IsCanonicalGeneralLinearFormClass
  rw [map_zero]
  exact isGeneralLinearFormClass_zero F r _ _

theorem IsCanonicalGeneralLinearFormClass.add {v w : V}
    {f g : ContinuousRationalFunctions F (r + 1)}
    (hv : IsCanonicalGeneralLinearFormClass F r v f)
    (hw : IsCanonicalGeneralLinearFormClass F r w g) :
    IsCanonicalGeneralLinearFormClass F r (v + w) (f + g) := by
  unfold IsCanonicalGeneralLinearFormClass at *
  rw [map_add]
  exact hv.add hw

theorem IsCanonicalGeneralLinearFormClass.smul (c : ℂ) {v : V}
    {f : ContinuousRationalFunctions F (r + 1)}
    (hv : IsCanonicalGeneralLinearFormClass F r v f) :
    IsCanonicalGeneralLinearFormClass F r (c • v) (c • f) := by
  unfold IsCanonicalGeneralLinearFormClass at *
  rw [map_smul]
  exact hv.smul c

theorem IsCanonicalGeneralLinearFormClass.sub {v w : V}
    {f g : ContinuousRationalFunctions F (r + 1)}
    (hv : IsCanonicalGeneralLinearFormClass F r v f)
    (hw : IsCanonicalGeneralLinearFormClass F r w g) :
    IsCanonicalGeneralLinearFormClass F r (v - w) (f - g) := by
  have h := hv.add (hw.smul (-1))
  rwa [neg_one_smul ℂ w, neg_one_smul ℂ g, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

theorem IsCanonicalGeneralLinearFormClass.sum {J : Type*} (s : Finset J) {v : J → V}
    {f : J → ContinuousRationalFunctions F (r + 1)}
    (hv : ∀ i ∈ s, IsCanonicalGeneralLinearFormClass F r (v i) (f i)) :
    IsCanonicalGeneralLinearFormClass F r (∑ i ∈ s, v i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCanonicalGeneralLinearFormClass_zero (F := F) (r := r)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

/-- **Norms of canonical classes.** The squared norm of the canonical class of a continuous
rational-invariant function `f` is the integral of `|f|²` over the norm-one rational quotient,
evaluated at chosen representatives. -/
theorem enorm_sq_eq_lintegral_of_isCanonicalGeneralLinearFormClass {v : V}
    {f : ContinuousRationalFunctions F (r + 1)}
    (hv : IsCanonicalGeneralLinearFormClass F r v f) :
    ‖v‖ₑ ^ 2 = ∫⁻ q : NormOneRationalQuotient F G,
      ‖ContinuousRationalFunctions.evaluate F (r + 1) f
        (adelicHomeomorph F (r + 1) q.out.val)‖ₑ ^ 2 ∂normOneRationalQuotientHaarMeasure F G := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let E := normOneToPositiveQuotient F G T i
  let u := (canonicalL2Equiv F G).symm v
  let ν := normOneRationalQuotientHaarMeasure F G
  have hE : Measurable E := measurable_from_quotient.mpr
    ((LeftCosetSpace.measurable_mk _).comp measurable_subtype_coe)
  obtain ⟨h₀, hh₀, hv₀⟩ := hv
  have hnorm : ‖v‖ₑ = ‖u‖ₑ := ((canonicalL2Equiv F G).symm.enorm_map v).symm
  rw [hnorm, Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  have hm : Measurable fun x => ‖(u : _ → ℂ) x‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable u).measurable.enorm.pow_const 2
  change (∫⁻ x, ‖(u : _ → ℂ) x‖ₑ ^ 2 ∂Measure.map E ν) = _
  rw [lintegral_map hm hE]
  have hAE := ae_eq_comp hE.aemeasurable hv₀
  refine lintegral_congr_ae ?_
  filter_upwards [hAE] with q hq
  rw [show ((u : _ → ℂ) (E q)) = h₀ (E q) from hq, ← hh₀,
    evaluate_continuousGeneralLinearEquiv_at_point]
  congr 2
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

variable (F r) in
/-- **Norms of canonical classes (statement).** For every canonical `L²([GL_{r+1}])` class `v`
of a continuous rational-invariant function `f`, `‖v‖² = ∫ |f(q)|² dq` over the norm-one rational
quotient, with `f` evaluated at chosen representatives. -/
def CanonicalFormClassNormStatement : Prop :=
  ∀ (v : V) (f : ContinuousRationalFunctions F (r + 1)),
    IsCanonicalGeneralLinearFormClass F r v f →
    ‖v‖ₑ ^ 2 = ∫⁻ q : NormOneRationalQuotient F G,
      ‖ContinuousRationalFunctions.evaluate F (r + 1) f
        (adelicHomeomorph F (r + 1) q.out.val)‖ₑ ^ 2 ∂normOneRationalQuotientHaarMeasure F G

theorem canonicalFormClassNorm : CanonicalFormClassNormStatement F r :=
  fun _ _ hv => enorm_sq_eq_lintegral_of_isCanonicalGeneralLinearFormClass hv

end Langlands.Automorphic.DiscreteHeckeIsolation
