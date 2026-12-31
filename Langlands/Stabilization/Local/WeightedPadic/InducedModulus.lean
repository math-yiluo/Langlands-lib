import Langlands.Stabilization.Local.WeightedPadic.InducedSections
import Langlands.Stabilization.Local.TwistedIwasawa
import Langlands.Representation.Aubert.General.Conjugation
import Langlands.Representation.Aubert.General.SemidirectHaarModulus
import Langlands.Representation.Exponents.LeviInductionUnitarityProof
import Langlands.Representation.Induction.CompactQuotientDuality

/-! # The parabolic Haar character of the twisted origin -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.InducedSections
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances

private theorem borel_char {H : Type*} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    (a : H ≃ₜ* H) :
    (letI : MeasurableSpace H := borel H
     letI : BorelSpace H := ⟨rfl⟩
     mulEquivHaarChar a) = mulEquivHaarChar a := by
  borelize H
  rfl

private theorem restrictProduct {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {P L U : Subgroup G} [LocallyCompactSpace P] [LocallyCompactSpace L] [LocallyCompactSpace U]
    (h : IsSemidirectDecomposition P L U) (hp : Continuous h.projection)
    (e : G ≃ₜ* G) (l : L ≃ₜ* L) (u : U ≃ₜ* U)
    (hl : ∀ m : L, (l m : G) = e m) (hu : ∀ n : U, (u n : G) = e n) :
    ∃ a : P ≃ₜ* P, (∀ q : P, (a q : G) = e q) ∧
      mulEquivHaarChar a = mulEquivHaarChar l * mulEquivHaarChar u := by
  let c := h.coordinates hp
  let b := (c.symm.trans (l.toHomeomorph.prodCongr u.toHomeomorph)).trans c
  have hb (m : L) (n : U) : b (c (m,n)) = c (l m, u n) := by
    change c (l.toHomeomorph.prodCongr u.toHomeomorph (c.symm (c (m,n)))) = _
    rw [c.symm_apply_apply]
    rfl
  have hv (q : P) : (b q : G) = e q := by
    obtain ⟨⟨m,n⟩, rfl⟩ := c.surjective q
    rw [hb]
    change (l m : G) * (u n : G) = e ((m : G) * (n : G))
    rw [map_mul, hl, hu]
  let a : P ≃ₜ* P :=
    { b with
      map_mul' := by
        intro x y
        apply Subtype.ext
        change (b (x*y) : G) = (b x : G) * (b y : G)
        rw [hv, hv, hv, Subgroup.coe_mul, map_mul] }
  refine ⟨a, hv, ?_⟩
  rw [← borel_char a, ← borel_char l, ← borel_char u]
  exact h.haarChar_eq_mul hp a l u hb

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F} (Q : SourceLevi M N)

abbrev originAd := (rationalTwist M.α).continuousAd Q.L.chart.ambient Q.L.z
abbrev leviAd := (rationalTwist N.α).continuousAd Q.L.chart.levi 1

private theorem ad_mul {H : SourceSpace F} (ht : (rationalTwist H.α).IsTopological)
    (z x : rationalPoints H.G) :
    (rationalTwist H.α).continuousAd ht z x * z = z * rationalPoints.mapEquiv H.α x :=
  ((rationalTwist H.α).right_eq_left_ad z x).symm

private theorem ad_levi (m : rationalPoints N.G) :
    Q.L.chart.i (leviAd Q m) = originAd Q (Q.L.chart.i m) := by
  apply mul_right_cancel (b := Q.L.z)
  have h := Q.L.chart.right 1 m
  rw [Q.L.origin, Q.L.origin, map_one, one_mul] at h
  rw [originAd, ad_mul (H := M)]
  have hl := ad_mul (H := N) Q.L.chart.levi 1 m
  rw [mul_one, one_mul] at hl
  rw [leviAd, hl]
  change Q.L.chart.i (1 * rationalPoints.mapEquiv N.α m) * Q.L.z = _ at h
  rw [one_mul] at h
  exact h

theorem unimodular (H : SourceSpace F) (g : rationalPoints H.G) :
    Measure.modularCharacter g = 1 :=
  rationalPoints_modularCharacter_eq_one RationalPointFamily.rationalReductiveUnimodularity
    standardCocharacter H.D.reductive g

variable [CharZero F] (hIw : TwistedIwasawa.Statement)

include hIw in
private theorem ad_haar (H : SourceSpace F) (ht : (rationalTwist H.α).IsTopological)
    (z : rationalPoints H.G) : mulEquivHaarChar ((rationalTwist H.α).continuousAd ht z) = 1 := by
  let e := (rationalTwist H.α).continuousAd ht z
  have e1 : (⇑e) = (· * z⁻¹) ∘ ((z * ·) ∘ (rationalPoints.mapEquiv H.α)) := by
    funext x
    exact eq_mul_inv_of_mul_eq (ad_mul (H := H) ht z x)
  have hm : Measure.map e H.D.dg = H.D.dg := by
    have hα := (hIw H).2.1
    rw [e1, ← Measure.map_map (measurable_mul_const _) ((measurable_const_mul _).comp hα.measurable),
        ← Measure.map_map (measurable_const_mul _) hα.measurable, hα.map_eq, map_mul_left_eq_self]
    have h : TopologicalSpace.MetrizableSpace (rationalPoints H.G) := inferInstance
    have : H.D.dg.Regular := inferInstance
    have hr := Measure.modularCharacterFun_eq_haarScalarFactor H.D.dg z⁻¹
    have hi := unimodular H z⁻¹
    change Measure.modularCharacterFun z⁻¹ = 1 at hi
    have : (Measure.map (· * z⁻¹) H.D.dg).Regular := Measure.Regular.map (Homeomorph.mulRight z⁻¹)
    rw [Measure.isMulLeftInvariant_eq_smul_of_regular (Measure.map (· * z⁻¹) H.D.dg) H.D.dg, ← hr, hi, one_smul]
  have h : TopologicalSpace.MetrizableSpace (rationalPoints H.G) := inferInstance
  have : H.D.dg.Regular := inferInstance
  simpa only [one_pow] using haarScale H.D.dg e 1 zero_lt_one (by rw [hm]; simp)

omit [CharZero F] in
private theorem radical_action (U : Subgroup (rationalPoints M.G))
    [LocallyCompactSpace U] (hU : Q.L.chart.U = U) :
    ∃ u : U ≃ₜ* U, (∀ n : U, (u n : rationalPoints M.G) = originAd Q n) ∧
      mulEquivHaarChar u = Q.L.chart.root 1 ^ 2 := by
  subst U
  refine ⟨Q.L.chart.adU 1, ?_, ?_⟩
  · intro n
    rw [Q.L.chart.restrict, Q.L.origin, map_one, one_mul]
    rfl
  · have : TopologicalSpace.MetrizableSpace (rationalPoints M.G) := inferInstance
    have : TopologicalSpace.PseudoMetrizableSpace Q.L.chart.U :=
      TopologicalSpace.PseudoMetrizableSpace.subtype (Q.L.chart.U : Set (rationalPoints M.G))
    exact haarScale Q.L.chart.du _ _ (Q.L.chart.positive 1) (Q.L.chart.modulus 1)

include hIw in
theorem originAd_haar : mulEquivHaarChar (originAd Q) = 1 :=
  ad_haar hIw M Q.L.chart.ambient Q.L.z

include hIw in
theorem parabolic_action [LocallyCompactSpace (pointImage Q.L.incl)] :
    ∃ a : pointImage Q.L.incl ≃ₜ* pointImage Q.L.incl,
      (∀ q : pointImage Q.L.incl, (a q : rationalPoints M.G) = originAd Q q) ∧
      mulEquivHaarChar a = Q.L.chart.root 1 ^ 2 := by
  have : LocallyCompactSpace (pointImage (Q.L.levi ≫ Q.L.incl)) :=
    (isClosed_pointImage_comp Q.L.incl Q.L.levi Q.L.parabolic.isClosedSubgroup
      Q.L.rational.isClosedSubgroup).locallyCompactSpace
  have : LocallyCompactSpace (pointImage (Q.L.radical ≫ Q.L.incl)) :=
    (radicalClosed Q).locallyCompactSpace
  let c := leviEquiv Q
  let l := (c.symm.trans (leviAd Q)).trans c
  have hl (m : pointImage (Q.L.levi ≫ Q.L.incl)) : (l m : rationalPoints M.G) = originAd Q m := by
    obtain ⟨m, rfl⟩ := c.surjective m
    have hh := ad_levi Q m
    rw [Q.L.points, Q.L.points] at hh
    change (c (leviAd Q (c.symm (c m))) : rationalPoints M.G) = _
    rw [c.symm_apply_apply]
    exact hh
  have hc : mulEquivHaarChar l = 1 := (mulEquivHaarChar_trans_symm c.symm (leviAd Q)).trans
    (ad_haar hIw N Q.L.chart.levi 1)
  obtain ⟨u, hu, hchar⟩ := radical_action Q (pointImage (Q.L.radical ≫ Q.L.incl)) Q.L.range
  obtain ⟨a, ha, ht⟩ := restrictProduct (decomp Q)
    (continuous_projection_pointImage Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic Q.L.rational
      Q.L.unipotent Q.L.decomposition) (originAd Q) l u hl hu
  rw [hc, one_mul, hchar] at ht
  exact ⟨a, ha, ht⟩

end Langlands.Stabilization.Local.WeightedPadic.InducedSections
