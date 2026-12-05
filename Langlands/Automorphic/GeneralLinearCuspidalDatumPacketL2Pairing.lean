import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketGram
import Langlands.Automorphic.GroupSchemeFiniteLevel

/-! # Canonical `L²` pairings of continuous automorphic functions on `GL_{r+1}`

The inner product in canonical `L²([GL_{r+1}])` of the classes of two continuous functions on
`GL_{r+1}(F) \ GL_{r+1}(𝔸)` is the integral over the norm-one rational quotient of the product
of their values at the chosen norm-one representatives. For the classes of pseudo-Eisenstein
packets of cuspidal data this integral is that of `cuspidalDatumPacketPairing`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme AdelicGroupPoints GeneralLinearGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)

private local instance packetL2GLAffine : IsAffine (GLG).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) _
private local instance packetL2GLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin (r + 1))).smooth
  inferInstance

variable (F r) in
/-- The pairing on the norm-one rational quotient of `GL_{r+1}` of two continuous functions on
`GL_{r+1}(F) \ GL_{r+1}(𝔸)`: the integral over cosets `q` of the conjugate of the value of `f` at
the matrix of the chosen representative `q.out`, times the value of `f'` there. -/
def normOneRationalPairing (f f' : ContinuousRationalFunctions F (r + 1)) : ℂ :=
  ∫ q : NormOneRationalQuotient F GLG,
    conj (ContinuousRationalFunctions.evaluate F (r + 1) f (adelicHomeomorph F (r + 1) q.out.val)) *
      ContinuousRationalFunctions.evaluate F (r + 1) f' (adelicHomeomorph F (r + 1) q.out.val)
    ∂normOneRationalQuotientHaarMeasure F GLG

/-- The class in canonical `L²` of a continuous function `f`, composed with the inclusion of the
norm-one rational quotient, is almost everywhere the value of `f` at the matrix of the chosen
norm-one representative. -/
theorem normOneToQuotient_ae_eq_of_isCanonicalGeneralLinearFormClass
    {y : Lp ℂ 2 (canonicalMeasure F GLG)} {f : ContinuousRationalFunctions F (r + 1)}
    (hy : IsCanonicalGeneralLinearFormClass F r y f) :
    (fun q => y (normOneToQuotient F GLG (canonicalRestrictionTorus F GLG)
        (canonicalRestrictionComponent F GLG) q)) =ᵐ[normOneRationalQuotientHaarMeasure F GLG]
      fun q => ContinuousRationalFunctions.evaluate F (r + 1) f
        (adelicHomeomorph F (r + 1) q.out.val) := by
  obtain ⟨h, hf, hae⟩ := hy
  let hsub := canonicalSubgroup_eq_imageSubgroup F GLG
  let e := quotientMeasurableEquiv F GLG hsub
  have he : MeasurePreserving e _ _ := measurePreserving_quotientMeasurableEquiv F GLG hsub
  have h1 : (y : CanonicalQuotient F GLG → ℂ) =ᵐ[canonicalMeasure F GLG]
      fun c => ((canonicalL2Equiv F GLG).symm y) (e.symm c) := by
    have h0 := coeFn_quotientL2Equiv F GLG hsub ((canonicalL2Equiv F GLG).symm y)
    rwa [show quotientL2Equiv F GLG hsub ((canonicalL2Equiv F GLG).symm y) = y from
      (canonicalL2Equiv F GLG).apply_symm_apply y] at h0
  have h2 := (he.symm e).quasiMeasurePreserving.ae_eq_comp hae
  have h4 := ae_eq_comp (measurable_normOneToQuotient F GLG _ _).aemeasurable (h1.trans h2)
  refine h4.trans (Filter.Eventually.of_forall fun q => ?_)
  have hq : e.symm (normOneToQuotient F GLG (canonicalRestrictionTorus F GLG)
      (canonicalRestrictionComponent F GLG) q) =
        normOneToPositiveQuotient F GLG (canonicalTorus F GLG) (canonicalComponent F GLG) q := by
    rw [MeasurableEquiv.symm_apply_eq]
    exact (quotientMeasurableEquiv_normOneToPositiveQuotient F GLG hsub q).symm
  change h (e.symm _) = _
  beta_reduce
  rw [hq, ← hf, GroupSchemeFunctions.evaluate_continuousGeneralLinearEquiv_at_point]
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

/-- **Canonical `L²` pairings on the norm-one quotient.** If `y` and `y'` are the classes in
canonical `L²([GL_{r+1}])` of continuous functions `f` and `f'` on
`GL_{r+1}(F) \ GL_{r+1}(𝔸)`, then `⟪y, y'⟫ = normOneRationalPairing F r f f'`. -/
theorem inner_eq_normOneRationalPairing
    {y y' : Lp ℂ 2 (canonicalMeasure F GLG)} {f f' : ContinuousRationalFunctions F (r + 1)}
    (hy : IsCanonicalGeneralLinearFormClass F r y f)
    (hy' : IsCanonicalGeneralLinearFormClass F r y' f') :
    inner ℂ y y' = normOneRationalPairing F r f f' := by
  have h := normOneToQuotient_ae_eq_of_isCanonicalGeneralLinearFormClass hy
  have h' := normOneToQuotient_ae_eq_of_isCanonicalGeneralLinearFormClass hy'
  rw [MeasureTheory.L2.inner_def]
  change ∫ c, inner ℂ (y c) (y' c) ∂(Measure.map (normOneToQuotient F GLG
    (canonicalRestrictionTorus F GLG) (canonicalRestrictionComponent F GLG))
      (normOneRationalQuotientHaarMeasure F GLG)) = _
  rw [integral_map (measurable_normOneToQuotient F GLG _ _).aemeasurable
    ((Lp.aestronglyMeasurable y).inner (Lp.aestronglyMeasurable y'))]
  unfold normOneRationalPairing
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with q hq hq'
  rw [RCLike.inner_apply, hq, hq', mul_comm]

/-- **Canonical `L²` pairings of datum packets.** If `y` and `y'` are the classes in canonical
`L²([GL_{r+1}])` of continuous functions that coincide with the pseudo-Eisenstein packets
`cuspidalDatumPacket d hd φ h₀` and `cuspidalDatumPacket d' hd' ψ h₀'` of two cuspidal data, then
`⟪y, y'⟫` is the integral of `cuspidalDatumPacketPairing d hd d' hd' φ ψ h₀ h₀'` over the
norm-one rational quotient. -/
theorem inner_eq_integral_cuspidalDatumPacketPairing {k k' : ℕ} {d : Fin k → ℕ}
    {hd : ∑ j, (d j + 1) = r + 1} {d' : Fin k' → ℕ} {hd' : ∑ j, (d' j + 1) = r + 1}
    {φ ψ : AdelicGL F (r + 1) → ℂ} {h₀ : (Fin k → ℝ) → ℂ} {h₀' : (Fin k' → ℝ) → ℂ}
    {y y' : Lp ℂ 2 (canonicalMeasure F GLG)} {f f' : ContinuousRationalFunctions F (r + 1)}
    (hy : IsCanonicalGeneralLinearFormClass F r y f)
    (hy' : IsCanonicalGeneralLinearFormClass F r y' f')
    (hf : ∀ g, ContinuousRationalFunctions.evaluate F (r + 1) f g = cuspidalDatumPacket d hd φ h₀ g)
    (hf' : ∀ g, ContinuousRationalFunctions.evaluate F (r + 1) f' g =
      cuspidalDatumPacket d' hd' ψ h₀' g) :
    inner ℂ y y' = ∫ q, cuspidalDatumPacketPairing d hd d' hd' φ ψ h₀ h₀' q
      ∂normOneRationalQuotientHaarMeasure F GLG := by
  rw [inner_eq_normOneRationalPairing hy hy']
  unfold normOneRationalPairing cuspidalDatumPacketPairing
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [hf, hf']
  exact mul_comm _ _

end Langlands.Automorphic.DiscreteHeckeIsolation
