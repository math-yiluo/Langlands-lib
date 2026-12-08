import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.Shimura.PEL.HarrisKottwitzProductTraceMeasure
import Langlands.TraceFormula.L2Factorization.AdelicSetting

/-! # The canonical integrated action in Harris product coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
  Langlands.GroupScheme Langlands.Global.PositiveRealTorus

section CanonicalAverage

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "Ga" => AdelicGroupPoints F G
local notation "L₂" => Lp ℂ 2 (canonicalMeasure F G)
local notation "R" => canonicalL2BoundedRightAction hG

/-- The positive canonical split centre acts trivially on the canonical quotient. -/
theorem canonicalL2BoundedRightAction_eq_one_of_mem_canonicalSubgroup
    (a : Ga) (ha : a ∈ canonicalSubgroup F G) : R a = 1 := by
  let Λ := canonicalRationalSubgroup F G
  have hΛ : canonicalSubgroup F G ≤ Λ := le_sup_left
  have haΛ : a ∈ Λ := hΛ ha
  have haZ := canonicalSubgroup_le_center F G ha
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  rw [canonicalL2BoundedRightAction_apply, one_apply_eq_self]
  refine (Lp.coeFn_compMeasurePreserving v
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG a)).trans ?_
  apply Filter.Eventually.of_forall
  intro q
  change v (LeftCosetSpace.rightTranslate Λ a q) = v q
  congr 1
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Λ q
  rw [LeftCosetSpace.rightTranslate_mk, Subgroup.mem_center_iff.mp haZ x]
  exact LeftCosetSpace.mk_subgroup_mul Λ ⟨a, haΛ⟩ x

/-- The canonical footprint of an adelic point on the norm-one group has
the same right regular action as the point. -/
theorem canonicalL2BoundedRightAction_normOneProjection (a : Ga) :
    R ((canonicalNormOneProjection F G hG).proj a).val = R a := by
  let p := canonicalNormOneProjection F G hG
  let x := p.proj a
  let z := a * (x : Ga)⁻¹
  have hz : p.proj z = 1 := by
    change p.proj (a * (x : Ga)⁻¹) = 1
    rw [map_mul, map_inv, p.fixes]
    exact mul_inv_cancel x
  have hza : z ∈ canonicalSubgroup F G :=
    p.ker_eq ▸ (show z ∈ p.proj.toMonoidHom.ker from hz)
  have hzx : z * (x : Ga) = a := inv_mul_cancel_right _ _
  change R (x : Ga) = R a
  rw [← hzx, map_mul, canonicalL2BoundedRightAction_eq_one_of_mem_canonicalSubgroup F G hG z hza,
    one_mul]

set_option maxHeartbeats 1700000 in
/-- Integrating on the canonical quotient first averages the test over the
positive split centre and then integrates the norm-one orbit. -/
theorem canonicalIntegratedAction_eq_normOneAverage
    (ψ : Ga → ℂ) (hψ : Integrable ψ (Measure.haar : Measure Ga)) (v : L₂) :
    Integrable (fun x : normOneSubgroup F G => canonicalNormOneAverage F G hG ψ x • R x v)
      Measure.haar ∧
    canonicalIntegratedAction F G hG ψ hψ v =
      ∫ x : normOneSubgroup F G, canonicalNormOneAverage F G hG ψ x • R x v ∂Measure.haar := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F G hG
  have hs := isSplitComponent_canonicalComponent F G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let p := normOneDecomposition F G T i hi I e
  let ma := normalizedPositiveHaarMeasure F G T i hi I e hs.1.2
  let : SigmaFinite ma := normalizedPositiveHaarMeasure_sigmaFinite F G T i hi I e hs.1.2
  let f (a : Ga) := ψ a • R a v
  have hf : Integrable f (Measure.haar : Measure Ga) := by
    refine (hψ.norm.mul_const ‖v‖).mono'
      (hψ.aestronglyMeasurable.smul
        (continuous_canonicalL2RightAction_orbit hG v).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun a => by
      change ‖ψ a • R a v‖ ≤ ‖ψ a‖ * ‖v‖
      rw [norm_smul, L2Factorization.norm_Rb F G hG]
  have hp := map_normalizedPositiveHaarMeasure_prod F G T i hi I e hs.1.2
  have hfp : Integrable (f ∘ p) (ma.prod Measure.haar) := by
    rw [← hp] at hf
    exact (integrable_map_equiv p.toMeasurableEquiv f).mp hf
  have hfib (x : normOneSubgroup F G) :
      (∫ a, f (p (a, x)) ∂ma) =
        canonicalNormOneAverage F G hG ψ x • R x v := by
    have hpos (a : intrinsicSubgroup F T) :
        R (positivePointMap F G T i a) = 1 := by
      apply canonicalL2BoundedRightAction_eq_one_of_mem_canonicalSubgroup
      rw [canonicalSubgroup_eq_imageSubgroup]
      exact ⟨a.val, a.property, rfl⟩
    have hpoint (a : intrinsicSubgroup F T) :
        f (p (a, x)) = ψ (positivePointMap F G T i a * x.val) • R x v := by
      change ψ (positivePointMap F G T i a * x.val) •
        R (positivePointMap F G T i a * x.val) v = _
      rw [map_mul, hpos, one_mul]
    simp only [hpoint, integral_smul_const]
    unfold canonicalNormOneAverage
    rw [intrinsicPositiveHaarMeasure_eq F G T i hi I e hs.1.2 hs.1.1.1]
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_apply, hfib] using hfp.integral_prod_right
  · rw [L2Factorization.canonicalIntegratedAction_apply]
    change (∫ a, f a ∂Measure.haar) = _
    rw [← hp]
    calc
      _ = ∫ y, (f ∘ p) y ∂ma.prod Measure.haar :=
        integral_map_equiv p.toMeasurableEquiv f
      _ = ∫ x : normOneSubgroup F G, ∫ a, f (p (a, x)) ∂ma ∂Measure.haar :=
        integral_prod_symm _ hfp
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hfib)

end CanonicalAverage

end Langlands.TraceFormula

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.TraceFormula
open Langlands.HarmonicAnalysis (SchwartzBruhat)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Ga" => AdelicGroupPoints ℚ G
local notation "G₁" => normOne s
local notation "Gf" => (s).FiniteAdelicPoints
local notation "H" => QuotientPoints s
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)

local instance productActionFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance productActionFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

set_option maxHeartbeats 1500000 in
/-- The real norm-one action on the canonical automorphic Hilbert space. -/
def harrisNormOneRightAction (hG : IsConnectedReductive G) : G₁ →* (L₂ →L[ℂ] L₂) := by
  let R : Ga →* (L₂ →L[ℂ] L₂) := canonicalL2BoundedRightAction hG
  let a : G₁ →* Ga := (ofInfinite ℚ G).toMonoidHom.comp
    (D.infiniteAdelicPointsContinuousEquiv.symm.toMonoidHom.comp (normOne s).subtype)
  exact R.comp a

set_option maxHeartbeats 1500000 in
/-- The finite adelic action on the canonical automorphic Hilbert space. -/
def harrisFiniteRightAction (hG : IsConnectedReductive G) : Gf →* (L₂ →L[ℂ] L₂) := by
  let R : Ga →* (L₂ →L[ℂ] L₂) := canonicalL2BoundedRightAction hG
  let a : Gf →* Ga :=
    (ofFinite ℚ G).toMonoidHom.comp D.finiteAdelicPointsContinuousEquiv.symm.toMonoidHom
  exact R.comp a

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
set_option maxHeartbeats 1700000 in
private theorem rightAction_normOneAdelicPointsContinuousEquiv_symm
    (hG : IsConnectedReductive G) (hD : D.IsDivision)
    (u : G₁) (g : Gf) :
    canonicalL2BoundedRightAction hG ((D.normOneAdelicPointsContinuousEquiv hD hG).symm (u, g)) =
      D.harrisNormOneRightAction hG u * D.harrisFiniteRightAction hG g := by
  let a := ofInfinite ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm u.val)
  let b := ofFinite ℚ G (D.finiteAdelicPointsContinuousEquiv.symm g)
  let p := canonicalNormOneProjection ℚ G hG
  let e := D.normOneAdelicPointsContinuousEquiv hD hG
  have hau : D.adelicPointsContinuousEquiv a = (u.val, 1) := by
    simp only [a, D.adelicPointsContinuousEquiv_ofInfinite, ContinuousMulEquiv.apply_symm_apply]
  have hbg : D.adelicPointsContinuousEquiv b = (1, g) := by
    simp only [b, D.adelicPointsContinuousEquiv_ofFinite, ContinuousMulEquiv.apply_symm_apply]
  have hu : normalized s u.val = u := by
    apply Subtype.ext
    simp [normalized, scale_normOne]
  have hp : e (p.proj (a * b)) = (u, g) := by
    rw [D.canonicalNormOneProjection_chart, map_mul, hau, hbg]
    simp only [Prod.mk_mul_mk, mul_one, one_mul, hu]
  have hpre : e.symm (u, g) = p.proj (a * b) := e.symm_apply_eq.mpr hp.symm
  rw [hpre, canonicalL2BoundedRightAction_normOneProjection, map_mul]
  rfl

omit [IsScalarTower E F A] in
set_option maxHeartbeats 2600000 in
/-- The product formula for the canonical integrated action. The scalar is the
ratio of the specified product Haar measure to the canonical quotient measure. -/
theorem canonicalIntegratedAction_eq_harrisProductIntegral (hG : IsConnectedReductive G)
    (hD : D.IsDivision)
    (m₁ : Measure G₁) [m₁.IsHaarMeasure] (mf : Measure Gf) [mf.IsHaarMeasure]
    {c : ℝ≥0}
    (hm : (Measure.map (fun x : G₁ × Gf => (x : H)) (m₁.prod mf) : Measure H) =
      c • D.normOneQuotientPointsHaar hD hG)
    {χ : Subgroup.center ((s).Points ℝ) →* ℂˣ} (f : TestFunction s χ) (φ : SchwartzBruhat Gf)
    (ψ : Ga → ℂ) (hψ : Integrable ψ (Measure.haar : Measure Ga))
    (havg : ∀ x : normOneSubgroup ℚ G,
      let y := D.normOneAdelicPointsContinuousEquiv hD hG x
      canonicalNormOneAverage ℚ G hG ψ x =
        f.toFun y.1.val * finiteWeightedTest s χ φ y.2)
    (v : L₂) :
    (c : ℂ) • canonicalIntegratedAction ℚ G hG ψ hψ v =
      ∫ u : G₁, f.toFun u.val • D.harrisNormOneRightAction hG u
        (∫ g, finiteWeightedTest s χ φ g • D.harrisFiniteRightAction hG g v ∂mf) ∂m₁ := by
  let : T2Space G₁ := t2Space_normOne s
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne s
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne s
  let : SecondCountableTopology Gf := D.secondCountableTopology_finiteAdelicPoints hD hG
  let w := finiteWeightedTest s χ φ
  let r := D.harrisNormOneRightAction hG
  let b := D.harrisFiniteRightAction hG
  let e := D.normOneAdelicPointsContinuousEquiv hD hG
  let j : (G₁ × Gf) ≃ₜ* H := ContinuousMulEquiv.refl _
  let em : normOneSubgroup ℚ G ≃ᵐ H := (e.trans j).toHomeomorph.toMeasurableEquiv
  let jm : (G₁ × Gf) ≃ᵐ H := j.toHomeomorph.toMeasurableEquiv
  let m := D.normOneQuotientPointsHaar hD hG
  let a (y : H) := (f.toFun y.1.val * w y.2) • r y.1 (b y.2 v)
  obtain ⟨hI, heq⟩ := canonicalIntegratedAction_eq_normOneAverage ℚ G hG ψ hψ v
  have hv (x : normOneSubgroup ℚ G) :
      a (e x) = canonicalNormOneAverage ℚ G hG ψ x • canonicalL2BoundedRightAction hG x v := by
    have hact := D.rightAction_normOneAdelicPointsContinuousEquiv_symm hG hD (e x).1 (e x).2
    change canonicalL2BoundedRightAction hG (e.symm (e x)) =
      r (e x).1 * b (e x).2 at hact
    change (f.toFun (e x).1.val * w (e x).2) • (r (e x).1 * b (e x).2) v = _
    rw [← hact, e.symm_apply_apply]
    exact congrArg (fun z : ℂ => z • canonicalL2BoundedRightAction hG x v) (havg x).symm
  have hcomp : a ∘ em =
      fun x : normOneSubgroup ℚ G =>
        canonicalNormOneAverage ℚ G hG ψ x • canonicalL2BoundedRightAction hG x v := funext hv
  have haI : Integrable a m :=
    (integrable_map_equiv em a).mpr (hcomp.symm ▸ hI)
  have ha : (∫ y, a y ∂m) = canonicalIntegratedAction ℚ G hG ψ hψ v := by
    rw [show m = Measure.map em Measure.haar from rfl, integral_map_equiv em]
    change (∫ x, (a ∘ em) x ∂Measure.haar) = _
    rw [hcomp]
    exact heq.symm
  have hj : Measure.map jm (m₁.prod mf) = c • m := hm
  have hIp : Integrable (a ∘ jm) (m₁.prod mf) :=
    (integrable_map_equiv jm a).mp (hj.symm ▸ haI.smul_measure_nnreal)
  have hw : Integrable w mf :=
    (isLocallyConstant_finiteWeightedTest s χ φ.property.1).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_finiteWeightedTest s χ φ.property.2)
  have hfI : Integrable (fun g => w g • b g v) mf := by
    have hb : Continuous fun g => b g v :=
      (L2Factorization.continuous_Rb ℚ G hG v).comp
        ((ofFinite ℚ G).continuous.comp D.finiteAdelicPointsContinuousEquiv.symm.continuous)
    refine (hw.norm.mul_const ‖v‖).mono'
      (hw.aestronglyMeasurable.smul hb.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun g => by
      rw [norm_smul]
      change ‖w g‖ * ‖canonicalL2BoundedRightAction hG _ v‖ ≤ _
      rw [L2Factorization.norm_Rb ℚ G hG]
  calc
    _ = ∫ y, a y ∂(c • m) := by rw [integral_smul_nnreal_measure, ha]; rfl
    _ = ∫ p, (a ∘ jm) p ∂m₁.prod mf := by
      rw [← hj]
      exact integral_map_equiv jm a
    _ = ∫ u : G₁, ∫ g : Gf, (f.toFun u.val * w g) • r u (b g v) ∂mf ∂m₁ :=
      integral_prod _ hIp
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      calc
        _ = ∫ g, f.toFun u.val • r u (w g • b g v) ∂mf :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp only [mul_smul, map_smul])
        _ = _ := by rw [integral_smul, (r u).integral_comp_comm hfI]

end Langlands.Shimura.CentralSimpleUnitaryData
