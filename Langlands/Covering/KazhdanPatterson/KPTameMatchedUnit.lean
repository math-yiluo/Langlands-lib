import Langlands.Covering.KazhdanPatterson.KPTameJordanOrbitalDescent
import Langlands.Covering.KazhdanPatterson.KPRelativeUnitComparison
import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # From cyclic matching to relative unit comparison -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula ValuativeRel
open GeneralLinearGroup (integralSubgroup)
open GeneralLinear (determinant)
open CharZeroLocalField (residueChar)
open JacquetLanglands
open scoped Classical

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] glMeasurableSpace glBorelSpace leftQuotient_borelSpace
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_secondCountableTopology

/-- At a Jordan decomposition in restriction of scalars coordinates, matching of
unit functions gives the relative comparison with the induction transfer factor. -/
def KPTameMatchedUnit (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] (d m : ℕ) : Prop :=
  0 < m * d → ∀ (b : Module.Basis (Fin d) F E) (g s : GeneralLinear (m * d) F)
      (z : GeneralLinear m E), IsRegularSemisimple z →
    IsTopologicalJordanDecomposition (residueChar F) g s (restrictionEmbedding b m z) →
    s ∈ integralSubgroup (Fin (m * d)) (valuation F).integer →
    z ∈ integralSubgroup (Fin m) (valuation E).integer →
    ∀ e : GeneralLinear m E ≃ₜ* glCentralizer s,
      (∀ x, (e x).val = restrictionEmbedding b m x) →
      (∀ x, (e x).val ∈ integralSubgroup (Fin (m * d)) (valuation F).integer ↔
        x ∈ integralSubgroup (Fin m) (valuation E).integer) →
    ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
      μG (integralSubgroup (Fin (m * d)) (valuation F).integer : Set (GeneralLinear (m * d) F)) = 1 →
      μH (integralSubgroup (Fin m) (valuation E).integer : Set (GeneralLinear m E)) = 1 →
    ∀ (κ : Fˣ →* Circle) (χ : Fˣ →* ℂˣ), (∀ t, (χ t : ℂ) = (κ t : ℂ)) →
    ∀ (σ : E ≃ₐ[F] E) (e₀ : E), KappaMatchAt b κ σ e₀ μG μH
      kpIntegralUnitFunction kpIntegralUnitFunction z →
    ∀ a c : ℂ, a = c * inductionTransferFactor b κ σ e₀ z →
      RelativeUnitComparison (integralSubgroup (Fin (m * d)) (valuation F).integer)
        g (restrictionEmbedding b m z) (χ.comp determinant) a c

set_option maxHeartbeats 1200000 in
theorem kpTameMatchedUnit {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] {d m : ℕ} : KPTameMatchedUnit F E d m := by
  intro hr b g s z hreg h hs hz e he hK μG _ μH _ hG hH κ χ hχ σ e₀ hmatch a c hac
    C hCg hCu hω ν hν hrν
  rw [← glCentralizer_eq_centralizer] at hCg hCu
  subst hCu
  let u := restrictionEmbedding b m z
  have hu : u ∈ integralSubgroup (Fin (m * d)) (valuation F).integer :=
    by rw [show u = (e z).val from (he z).symm]; exact (hK z).mpr hz
  have hT : IsClosed (glCentralizer u : Set (GeneralLinear (m * d) F)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id u
  have hU : IsClosed (glCentralizer z : Set (GeneralLinear m E)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id z
  let : LocallyCompactSpace (glCentralizer z) := hU.locallyCompactSpace
  let : LocallyCompactSpace (glCentralizer u) := hT.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer u) :=
    TopologicalSpace.Subtype.secondCountableTopology (glCentralizer u : Set (GeneralLinear (m * d) F))
  let μU : Measure (glCentralizer z) := Measure.haar
  let : μU.IsMulRightInvariant := ⟨fun x => by
    have heq : (· * x) = (x * ·) := funext fun y => glCentralizer_mul_comm hreg y x
    rw [heq, map_mul_left_eq_self]⟩
  obtain ⟨μT, hμT, hμTr, νG, νH, hνG, hνH, hmap, hdes⟩ :=
    kpTameJordanOrbitalDescent hr g s u h hs hu (glCentralizer u) hCg rfl e z (he z) hK
      μG μH hG hH μU
  have hmap' : Measure.map (fun x : glCentralizer z => restrictionEmbedding b m x.val) μU =
      Measure.map (fun x : glCentralizer u => x.val) μT := by
    simpa only [he] using hmap
  have hid := hmatch μU μT νH νG hνH hνG hmap'
  have hκ (x) (hx : x ∈ glCentralizer u) : (κ.comp determinant) x = 1 := by
    apply Subtype.ext
    change (κ (determinant x) : ℂ) = 1
    rw [← hχ, show χ (determinant x) = 1 from hω x hx, Units.val_one]
  rw [kappaOrbitalIntegral, dite_eq_left hκ, weightedOrbitalIntegral, ← hdes] at hid
  have hw : weightedOrbitFunction (κ.comp determinant) u hκ kpIntegralUnitFunction =
      fun q : LeftQuotient (glCentralizer u) => (χ (determinant q.out) : ℂ) *
        kpIntegralUnitFunction (q.out⁻¹ * u * q.out) := by
    funext q
    rw [hχ]
    exact congrArg (weightedOrbitFunction (κ.comp determinant) u hκ kpIntegralUnitFunction)
      (Quotient.out_eq q).symm
  rw [hw] at hid
  by_cases hzero : ν = 0
  · simp [hzero]
  let : ν.Regular := hν
  let : νG.Regular := hνG.regular
  let : μT.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μT
  obtain ⟨t, ht, rfl⟩ := exists_pos_smul_eq_of_rightInvariant_quotient (glCentralizer u) hT μT
    ν νG hzero hνG.nonzero hrν hνG.right_invariant
  simp only [MonoidHom.comp_apply, integral_smul_measure, ENNReal.toReal_ofReal ht.le, Complex.real_smul]
  rw [mul_left_comm a, mul_left_comm c, hac, mul_assoc c]
  exact congrArg (fun w => (t : ℂ) * (c * w)) hid

end Langlands.KazhdanPatterson
