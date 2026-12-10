import Langlands.Shimura.Unitary.HarrisClozelCompactTraceFormulas
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Norm-one and full orbital integrals on the unitary group of the Harris division datum

For the unitary group `G₀` of a Harris division datum, every adelic point has norm one
(`rationalUnitaryNormOneSubgroup_eq_top`), so the inclusion of the norm-one subgroup `N₀` is an
isomorphism of topological groups `unitaryNormOneHomeo : N₀ ≃ G₀(𝔸_ℚ)`. The positive split centre
`A₀` of `G₀` is trivial, the canonical norm-one average of `f` is `m · f` for the total mass `m`
of the positive Haar measure (`canonicalNormOneAverage_unitary`), and Haar measure on `G₀(𝔸_ℚ)` is
`m` times the image of Haar measure on `N₀` (`haar_eq_smul_map_unitaryNormOneHomeo`). The two
factors cancel: the orbital integral on `N₀` of the canonical norm-one average of `f` is the
orbital integral of `f` on `G₀(𝔸_ℚ)` (`twistedOrbitalIntegral_unitaryNormOneAverage`). -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.PositiveRealTorus
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula Langlands.GroupScheme
open scoped NNReal ENNReal CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hdiv : D.IsDivision) (hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "A₀" => intrinsicSubgroup ℚ (canonicalTorus ℚ G₀)
local notation "μA" => intrinsicPositiveHaarMeasure ℚ G₀ (canonicalTorus ℚ G₀)
  (canonicalComponent ℚ G₀) (canonical_characterRestrict_injective ℚ G₀
    centralSplitTorusCharacter hG₀)
  (isSplitComponent_canonicalComponent ℚ G₀).1.2 (isSplitComponent_canonicalComponent ℚ G₀).1.1.1

/-- The inclusion of the norm-one subgroup of the unitary group of the Harris division datum,
as an isomorphism of topological groups `N₀ ≃ G₀(𝔸_ℚ)`. -/
def unitaryNormOneHomeo : N₀ ≃ₜ* H₀ where
  toFun := Subtype.val
  invFun g := ⟨g, (rationalUnitaryNormOneSubgroup_eq_top D hdiv hG₀) ▸ Subgroup.mem_top g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp] theorem unitaryNormOneHomeo_apply (x : N₀) :
    unitaryNormOneHomeo D hdiv hG₀ x = (x : H₀) := rfl

include hdiv hG₀ in
/-- The positive split centre of `G₀` acts trivially: its points map to `1`. -/
theorem unitaryPositivePointMap_eq_one (a : A₀) :
    positivePointMap ℚ G₀ (canonicalTorus ℚ G₀) (canonicalComponent ℚ G₀) a = 1 := by
  rw [← positiveCentreEquiv_coe ℚ G₀ hG₀ a]
  exact Subgroup.mem_bot.mp ((le_of_eq (D.rationalUnitaryCanonicalSubgroup_eq_bot hdiv))
    (positiveCentreEquiv ℚ G₀ hG₀ a).property)

include hdiv hG₀ in
/-- The positive split centre of `G₀` is trivial. -/
theorem unitaryPositiveCentre_subsingleton : Subsingleton A₀ :=
  ⟨fun a b => (positiveCentreEquiv ℚ G₀ hG₀).injective (Subtype.ext (by
    rw [positiveCentreEquiv_coe, positiveCentreEquiv_coe,
      unitaryPositivePointMap_eq_one D hdiv hG₀, unitaryPositivePointMap_eq_one D hdiv hG₀]))⟩

/-- The total mass of the positive Haar measure `intrinsicPositiveHaarMeasure` on the positive
split centre `A₀` of `G₀`, as a real number. -/
def unitaryPositiveCentreMass : ℝ≥0 :=
  haveI := canonical_finiteIndex ℚ G₀ hG₀
  (μA Set.univ).toNNReal

include hdiv in
theorem unitaryPositiveCentreMass_spec :
    haveI := canonical_finiteIndex ℚ G₀ hG₀
    μA Set.univ = unitaryPositiveCentreMass D hG₀ ∧ 0 < unitaryPositiveCentreMass D hG₀ := by
  have := canonical_finiteIndex ℚ G₀ hG₀
  have := unitaryPositiveCentre_subsingleton D hdiv hG₀
  have : Finite A₀ := Finite.of_subsingleton
  have := intrinsicPositiveHaarMeasure_isHaarMeasure ℚ G₀ (canonicalTorus ℚ G₀)
    (canonicalComponent ℚ G₀) (canonical_characterRestrict_injective ℚ G₀
      centralSplitTorusCharacter hG₀)
    (isSplitComponent_canonicalComponent ℚ G₀).1.2
    (isSplitComponent_canonicalComponent ℚ G₀).1.1.1
  have hfin : μA Set.univ ≠ ∞ := measure_ne_top _ _
  have hpos : 0 < μA Set.univ := isOpen_univ.measure_pos _ Set.univ_nonempty
  refine ⟨(ENNReal.coe_toNNReal hfin).symm, ?_⟩
  exact ENNReal.toNNReal_pos hpos.ne' hfin

include hdiv in
/-- **The canonical norm-one average on `G₀`.** Since the positive split centre is trivial, the
canonical norm-one average of `f` at `x ∈ N₀` is `m · f(x)` with `m = unitaryPositiveCentreMass`. -/
theorem canonicalNormOneAverage_unitary (f : H₀ → ℂ) (x : N₀) :
    canonicalNormOneAverage ℚ G₀ hG₀ f x = (unitaryPositiveCentreMass D hG₀ : ℂ) * f x := by
  have h := (unitaryPositiveCentreMass_spec D hdiv hG₀).1
  unfold canonicalNormOneAverage
  simp_rw [unitaryPositivePointMap_eq_one D hdiv hG₀, one_mul]
  rw [integral_const, Complex.real_smul, measureReal_def, h, ENNReal.coe_toReal]

include hdiv in
/-- **Haar measures on `N₀` and `G₀(𝔸_ℚ)`.** Haar measure on `G₀(𝔸_ℚ)` is `m` times the image
of Haar measure on `N₀` under `unitaryNormOneHomeo`, with `m = unitaryPositiveCentreMass`. -/
theorem haar_eq_smul_map_unitaryNormOneHomeo :
    (haar : Measure H₀) =
      unitaryPositiveCentreMass D hG₀ • Measure.map (unitaryNormOneHomeo D hdiv hG₀)
        (haar : Measure N₀) := by
  have := canonical_finiteIndex ℚ G₀ hG₀
  obtain ⟨I, hI, ⟨e⟩⟩ := (isSplitComponent_canonicalComponent ℚ G₀).1.1.1
  let := Fintype.ofFinite I
  have hmp := measurePreserving_normOneDecomposition_intrinsic ℚ G₀ (canonicalTorus ℚ G₀)
    (canonicalComponent ℚ G₀) (canonical_characterRestrict_injective ℚ G₀
      centralSplitTorusCharacter hG₀) I e
    (isSplitComponent_canonicalComponent ℚ G₀).1.2
    (isSplitComponent_canonicalComponent ℚ G₀).1.1.1
  have hfun : ⇑(normOneDecomposition ℚ G₀ (canonicalTorus ℚ G₀) (canonicalComponent ℚ G₀)
      (canonical_characterRestrict_injective ℚ G₀ centralSplitTorusCharacter hG₀) I e) =
      (Subtype.val : N₀ → H₀) ∘ Prod.snd := by
    funext p
    rw [normOneDecomposition_apply, unitaryPositivePointMap_eq_one D hdiv hG₀, one_mul]
    rfl
  rw [← hmp.map_eq, hfun, ← Measure.map_map measurable_subtype_coe measurable_snd,
    Measure.map_snd_prod, (unitaryPositiveCentreMass_spec D hdiv hG₀).1,
    Measure.map_smul]
  · rfl
  · exact measurable_subtype_coe.aemeasurable

/-- The twisted centralizers for the identity twist correspond under `unitaryNormOneHomeo`. -/
theorem unitaryNormOneHomeo_twist (x : N₀) :
    unitaryNormOneHomeo D hdiv hG₀ (MonoidHom.id N₀ x) =
      MonoidHom.id H₀ (unitaryNormOneHomeo D hdiv hG₀ x) := rfl

include hdiv in
/-- **Orbital integrals on `N₀` and on `G₀(𝔸_ℚ)`.** Let `x ∈ N₀`, `μC` a right invariant measure on
the centralizer of `x` in `N₀` and `ν` a quotient measure compatible with Haar measure on `N₀` and
`μC`. Let `M` be the image of `μC` on the centralizer of `x` in `G₀(𝔸_ℚ)` and `ν'` a quotient
measure compatible with Haar measure on `G₀(𝔸_ℚ)` and `M`. Then for every `f : G₀(𝔸_ℚ) → ℂ`, the
orbital integral at `x` of the canonical norm-one average of `f` is the orbital integral of `f`
at `x` in `G₀(𝔸_ℚ)`. -/
theorem twistedOrbitalIntegral_unitaryNormOneAverage (x : N₀)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) x)) [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x)))
    (hν : IsCompatible _ (haar : Measure N₀) μC ν)
    (M : Measure (twistedCentralizer (MonoidHom.id H₀) (unitaryNormOneHomeo D hdiv hG₀ x)))
    [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    (hM : Measure.map (twistedCentralizerEquiv (unitaryNormOneHomeo D hdiv hG₀) (MonoidHom.id N₀)
      (MonoidHom.id H₀) (unitaryNormOneHomeo_twist D hdiv hG₀) x) μC = M)
    (ν' : Measure (LeftQuotient
      (twistedCentralizer (MonoidHom.id H₀) (unitaryNormOneHomeo D hdiv hG₀ x))))
    (hν' : IsCompatible _ (haar : Measure H₀) M ν') (f : H₀ → ℂ) :
    twistedOrbitalIntegral (MonoidHom.id N₀) x ν (canonicalNormOneAverage ℚ G₀ hG₀ f) =
      twistedOrbitalIntegral (MonoidHom.id H₀) (unitaryNormOneHomeo D hdiv hG₀ x) ν' f := by
  subst hM
  let e := unitaryNormOneHomeo D hdiv hG₀
  have h₁ := isCompatible_map_twistedOrbit e (MonoidHom.id N₀) (MonoidHom.id H₀)
    (unitaryNormOneHomeo_twist D hdiv hG₀) x (haar : Measure N₀) μC ν hν
  have hcl : IsClosed (twistedCentralizer (MonoidHom.id H₀) (e x) : Set H₀) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have h := IsCompatible.smul_eq_smul hcl h₁ hν'
    (haar_eq_smul_map_unitaryNormOneHomeo D hdiv hG₀) (b := 1) (one_smul _ _).symm
  rw [one_smul] at h
  have hfun : canonicalNormOneAverage ℚ G₀ hG₀ f =
      fun y => (unitaryPositiveCentreMass D hG₀ : ℂ) * (f ∘ e) y := by
    funext y
    exact canonicalNormOneAverage_unitary D hdiv hG₀ f y
  have hlin : twistedOrbitFunction (MonoidHom.id N₀) x
      (fun y => (unitaryPositiveCentreMass D hG₀ : ℂ) * (f ∘ e) y) =
      fun q => (unitaryPositiveCentreMass D hG₀ : ℂ) *
        twistedOrbitFunction (MonoidHom.id N₀) x (f ∘ e) q := by
    funext q
    induction q using Quotient.inductionOn with
    | h z => rfl
  have hR := (integrable_and_twistedOrbitalIntegral_map_equiv e (MonoidHom.id N₀)
    (MonoidHom.id H₀) (unitaryNormOneHomeo_twist D hdiv hG₀) x ν f).2
  rw [h, hfun]
  unfold twistedOrbitalIntegral at hR ⊢
  rw [hlin, integral_const_mul, integral_smul_nnreal_measure, hR, NNReal.smul_def,
    Complex.real_smul]

end Langlands.Shimura.HarrisClozel
