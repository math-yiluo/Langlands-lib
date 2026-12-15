import Langlands.Covering.KazhdanPatterson.KPTameQuotientDescent
import Langlands.Covering.KazhdanPatterson.KPIntegralStarOrbitSupport
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.RegularCentralizer

/-! # Descent of the spherical unit at a topological Jordan decomposition -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula ValuativeRel
open GeneralLinearGroup (integralSubgroup)
open CharZeroLocalField (residueChar)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] glMeasurableSpace glBorelSpace leftQuotient_borelSpace
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_secondCountableTopology


/-- In integral coordinates on the torsion centralizer, the ordinary unit integral
at the full element reduces to the unit integral at the contracting part. -/
def KPTameJordanOrbitalDescent (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (r m : ℕ) : Prop :=
  0 < r → ∀ (g s u : GeneralLinear r F), IsTopologicalJordanDecomposition (residueChar F) g s u →
    s ∈ integralSubgroup (Fin r) (valuation F).integer → u ∈ integralSubgroup (Fin r) (valuation F).integer →
    ∀ C : Subgroup (GeneralLinear r F), C = glCentralizer g → C = glCentralizer u →
    ∀ (e : GeneralLinear m E ≃ₜ* glCentralizer s) (z : GeneralLinear m E), (e z).val = u →
      (∀ x, (e x).val ∈ integralSubgroup (Fin r) (valuation F).integer ↔
        x ∈ integralSubgroup (Fin m) (valuation E).integer) →
    ∀ (μG : Measure (GeneralLinear r F)) [μG.IsHaarMeasure] (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
      μG (integralSubgroup (Fin r) (valuation F).integer : Set (GeneralLinear r F)) = 1 →
      μH (integralSubgroup (Fin m) (valuation E).integer : Set (GeneralLinear m E)) = 1 →
    ∀ (μU : Measure (glCentralizer z)) [μU.IsHaarMeasure] [μU.IsMulRightInvariant],
    ∃ (μT : Measure C) (_ : μT.IsHaarMeasure) (_ : μT.IsMulRightInvariant)
      (νG : Measure (LeftQuotient C)) (νH : Measure (LeftQuotient (glCentralizer z))),
      IsCompatible C μG μT νG ∧ IsCompatible (glCentralizer z) μH μU νH ∧
      Measure.map (fun x : glCentralizer z => (e x.val).val) μU =
        Measure.map (fun t : C => t.val) μT ∧
      (∫ q : LeftQuotient C, kpIntegralUnitFunction (q.out⁻¹ * g * q.out) ∂νG) =
        orbitalIntegral z νH kpIntegralUnitFunction

set_option maxHeartbeats 900000 in
theorem kpTameJordanOrbitalDescent {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {r m : ℕ} : KPTameJordanOrbitalDescent F E r m := by
  classical
  intro hr
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr.ne'
  intro g s u h hs hu C hCg hC e z hz he μG _ μH _ hG hH μU _ _
  subst C
  have hc (x : GeneralLinear m E) : (e x).val ∈ glCentralizer g ↔ x ∈ glCentralizer z := by
    rw [hC, glCentralizer_eq_centralizer u, glCentralizer_eq_centralizer z,
      Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff, ← hz]
    rw [← e.injective.eq_iff (a := x * z) (b := z * x), map_mul, map_mul]
    exact ⟨fun hmul => Subtype.ext hmul, fun hmul => congrArg Subtype.val hmul⟩
  have ho : IsOpen (integralSubgroup (Fin (r+1)) (valuation F).integer : Set (GeneralLinear (r+1) F)) :=
    GeneralLinearGroup.isOpen_integralSubgroup _ _ (Valuation.isOpen_integer (v := valuation F))
  let K : OpenSubgroup (GeneralLinear (r+1) F) := ⟨integralSubgroup (Fin (r+1)) (valuation F).integer, ho⟩
  have hK : IsCompact (K : Set (GeneralLinear (r+1) F)) :=
    GeneralLinearGroup.isCompact_integralSubgroup _ _ (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  have hH' : μH {x | (e x).val ∈ K} = 1 := by
    rwa [show {x | (e x).val ∈ K} =
      (integralSubgroup (Fin m) (valuation E).integer : Set (GeneralLinear m E)) from Set.ext he]
  let : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  let : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μH
  let : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F (r+1) μG
  let : μH.IsMulRightInvariant := generalLinear_haar_rightInvariant E m μH
  have hg : g ∈ integralSubgroup (Fin (r+1)) (valuation F).integer :=
    h.1.symm ▸ (integralSubgroup (Fin (r+1)) (valuation F).integer).mul_mem hs hu
  have hM := glCentralizer_le_jordanPart h
  obtain ⟨μT, hT, hTr, νG, νH, hνG, hνH, hmap, hdes⟩ :=
    kpTameQuotientDescent _ _ _ e hM
      (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id g)
      (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id s)
      (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id z)
      hc K hK μG μH hG hH' μU
  refine ⟨μT, hT, hTr, νG, νH, hνG, hνH, hmap, ?_⟩
  let f := twistedOrbitFunction (MonoidHom.id _) g kpIntegralUnitFunction
  have hf : (fun q : LeftQuotient (glCentralizer g) =>
      kpIntegralUnitFunction (q.out⁻¹ * g * q.out)) = f := by
    funext q
    exact congrArg f (Quotient.out_eq q)
  rw [hf]
  apply hdes f (twistedOrbitFunction (MonoidHom.id _) z kpIntegralUnitFunction)
    (continuous_kpIntegralOrbitFunction g ho).stronglyMeasurable _
    (fun k => kpIntegralOrbitFunction_rightTranslate g k.val k.property)
  · intro x
    change kpIntegralUnitFunction ((e x).val⁻¹ * g * (e x).val) = kpIntegralUnitFunction (x⁻¹ * z * x)
    have hx : (e x).val * s = s * (e x).val := by
      have hh : ∀ y ∈ glCentralizer s, y * s = s * y := by
        rw [glCentralizer_eq_centralizer]
        exact fun _ hy => Subgroup.mem_centralizer_singleton_iff.mp hy
      exact hh _ (e x).property
    have hconj : (e x).val⁻¹ * g * (e x).val = s * (e (x⁻¹ * z * x)).val := by
      rw [h.1, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hz,
        ← mul_assoc, (show Commute (e x).val s from hx).inv_left.eq]
      group
    unfold kpIntegralUnitFunction
    rw [hconj, show s * (e (x⁻¹ * z * x)).val ∈ integralSubgroup (Fin (r+1)) (valuation F).integer ↔
        x⁻¹ * z * x ∈ integralSubgroup (Fin m) (valuation E).integer from
      ((integralSubgroup (Fin (r+1)) (valuation F).integer).mul_mem_cancel_left hs).trans (he _)]
  · let P (M : Subgroup (GeneralLinear (r+1) F)) (hle : glCentralizer g ≤ M) :=
      Function.support f ⊆ leftQuotientProjection hle ⁻¹' compactOpenQuotientOrbit M K
    have step : ∀ M, M = glCentralizer s → ∀ hle, P M hle → P (glCentralizer s) hM := by
      rintro M rfl hle hsupp
      exact hsupp
    exact step (glCentralizer (s ^ 1)) (by rw [pow_one]) _
      (kpIntegralOrbitFunction_support (n := 1) K rfl hg h)

end Langlands.KazhdanPatterson
