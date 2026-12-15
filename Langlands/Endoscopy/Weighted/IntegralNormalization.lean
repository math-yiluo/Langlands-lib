import Langlands.Endoscopy.Weighted.ArthurWeight
import Langlands.Endoscopy.TwistedSpace

/-! # Changes of normalization for weighted orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration
open scoped NNReal

universe u v w z

section Integral
variable {Q : Type z} {I : Type u} [Finite I] {V : Type v} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The test on the orbit multiplied by the hull volume at the same coset. -/
def arthurIntegrand (μ : Measure V) [μ.IsAddHaarMeasure] (Y : Q → I → V) (f : Q → ℂ) : Q → ℂ :=
  fun x => (arthurWeight μ (Y x) : ℂ) * f x

/-- The discriminant, if used, is a separate prefactor. -/
def arthurIntegral [MeasurableSpace Q] (ν : Measure Q) (μ : Measure V) [μ.IsAddHaarMeasure]
    (Y : Q → I → V) (f : Q → ℂ) : ℂ :=
  ∫ x, arthurIntegrand μ Y f x ∂ν

end Integral

/-- The ambient, stabilizer, real Haar and test multipliers, followed by the dilation factor. -/
def normalizationFactor (a h c b : ℝ≥0) (r : ℝ) (d : ℕ) : ℝ :=
  (a : ℝ) / (h : ℝ) * (c : ℝ) * (b : ℝ) * r ^ d

/-- Use compatible measures on the same left quotient in both normalizations.
Only the product of the old weight and test needs to be integrable a priori. -/
def IntegralNormalizationStatement : Prop :=
  ∀ {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G), IsClosed (H : Set G) →
    ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (LeftQuotient H)]
      [BorelSpace (LeftQuotient H)]
      (dg dg' : Measure G) [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
      (dh dh' : Measure H) [dh.IsMulRightInvariant] [dh'.IsMulRightInvariant]
      [IsFiniteMeasureOnCompacts dh] [dh.IsOpenPosMeasure]
      (ν ν' : Measure (LeftQuotient H)),
      IsCompatible H dg dh ν → IsCompatible H dg' dh' ν' →
      ∀ a h : ℝ≥0, 0 < a → 0 < h → dg' = a • dg → dh' = h • dh →
        ν' = (a / h) • ν ∧
        ∀ {I : Type u} [Finite I] {V : Type v} [NormedAddCommGroup V]
          [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
          {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
          [MeasurableSpace W] [BorelSpace W]
          (μ : Measure V) [μ.IsAddHaarMeasure] (μ' : Measure W) [μ'.IsAddHaarMeasure]
          (e : V ≃ₗ[ℝ] W) (c b : ℝ≥0) (r : ℝ), 0 < c → 0 < b → 0 < r → μ' = c • μ.map e →
          ∀ (Y : LeftQuotient H → I → V) (t : LeftQuotient H → W) (f : LeftQuotient H → ℂ),
            Integrable (arthurIntegrand μ Y f) ν →
            let Y' := fun x i => t x + r • e (Y x i)
            let f' := fun x => (b : ℂ) * f x
            Integrable (arthurIntegrand μ' Y' f') ν' ∧
            arthurIntegral ν' μ' Y' f' =
              (normalizationFactor a h c b r (Module.finrank ℝ V) : ℂ) * arthurIntegral ν μ Y f

/-- A nonzero scale on the left works uniformly in all entries of a finite sum
exactly when each term with nonzero coefficient uses that scale. -/
def EndoscopicCancellationStatement : Prop :=
  ∀ {S : Type u} [Fintype S] (k : S → ℂ) (A : ℝ), A ≠ 0 → ∀ B : S → ℝ,
    (∀ (J : ℂ) (T : S → ℂ),
      ((A : ℂ) * J = ∑ s, k s * ((B s : ℂ) * T s)) ↔ (J = ∑ s, k s * T s)) ↔
    ∀ s, k s ≠ 0 → B s = A

/-- With a fixed ambient measure and test, a stabilizer multiplier `h` divides
the integral. Logarithmic heights contribute the relative-dimensional power. -/
example (hn : IntegralNormalizationStatement.{u,v,v,z})
    {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (LeftQuotient H)]
    [BorelSpace (LeftQuotient H)] (dg : Measure G) [dg.IsHaarMeasure]
    (dh dh' : Measure H) [dh.IsMulRightInvariant] [dh'.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts dh] [dh.IsOpenPosMeasure]
    (ν ν' : Measure (LeftQuotient H)) (hν : IsCompatible H dg dh ν)
    (hν' : IsCompatible H dg dh' ν') (h : ℝ≥0) (hh : 0 < h) (hm : dh' = h • dh)
    {I : Type u} [Finite I] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (Y : LeftQuotient H → I → V)
    (f : LeftQuotient H → ℂ) (hf : Integrable (arthurIntegrand μ Y f) ν)
    (q : ℕ) (hq : 1 < q) :
    ν' = h⁻¹ • ν ∧
    arthurIntegral ν' μ (fun x i => Real.log (q : ℝ) • Y x i) f =
      ((h : ℂ)⁻¹ * (Real.log (q : ℝ) : ℂ) ^ Module.finrank ℝ V) * arthurIntegral ν μ Y f := by
  obtain ⟨h₁, h₂⟩ := hn H hH dg dg dh dh' ν ν' hν hν' 1 h one_pos hh (one_smul _ _).symm hm
  refine ⟨by simpa using h₁, ?_⟩
  have he : μ = (1 : ℝ≥0) • μ.map (LinearEquiv.refl ℝ V) := by
    change μ = (1 : ℝ≥0) • μ.map id
    rw [one_smul, Measure.map_id]
  simpa [normalizationFactor] using (h₂ μ μ (LinearEquiv.refl ℝ V) 1 1 (Real.log (q : ℝ))
    one_pos one_pos (Real.log_pos (by exact_mod_cast hq)) he Y (fun _ => 0) f hf).2

/-- With unit mass on a point, the twisted orbit test gives the unweighted integral. -/
example {G X : Type*} [Group G] (B : TwistedSpace G X) (p : X)
    [MeasurableSpace (LeftQuotient (B.centralizer p))]
    (ν : Measure (LeftQuotient (B.centralizer p))) (f : X → ℂ) :
    arthurIntegral ν volume (fun _ (_ : Unit) => (0 : Fin 0 → ℝ)) (B.orbitFunction p f) =
      B.orbitalIntegral p ν f := by
  have hw : arthurWeight volume (fun _ : Unit => (0 : Fin 0 → ℝ)) = 1 := by
    simp only [arthurWeight, Set.range_const, Measure.real,
      show ({0} : Set (Fin 0 → ℝ)) = Set.univ from Set.eq_univ_of_forall fun x =>
        Set.mem_singleton_iff.mpr (Subsingleton.elim x 0)]
    simp [volume_pi]
  simp only [arthurIntegral, arthurIntegrand, hw, Complex.ofReal_one, one_mul,
    TwistedSpace.orbitalIntegral]

/-- With the test scaled by the inverse ambient multiplier, the ambient choices
can differ across terms. The other factors here are common. -/
example (hc : EndoscopicCancellationStatement.{u}) {S : Type u} [Fintype S]
    (k : S → ℂ) (J : ℂ) (T : S → ℂ) (a : ℝ≥0) (ha : 0 < a)
    (a' : S → ℝ≥0) (ha' : ∀ s, 0 < a' s) (h : ℝ≥0) (hh : 0 < h)
    (q : ℕ) (hq : 1 < q) (d : ℕ) :
    let r := Real.log (q : ℝ)
    ((normalizationFactor a h 1 a⁻¹ r d : ℂ) * J =
        ∑ s, k s * ((normalizationFactor (a' s) h 1 (a' s)⁻¹ r d : ℂ) * T s)) ↔
      J = ∑ s, k s * T s := by
  have hr : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hA : normalizationFactor a h 1 a⁻¹ (Real.log (q : ℝ)) d ≠ 0 := by
    unfold normalizationFactor
    positivity
  apply (hc k _ hA (fun s => normalizationFactor (a' s) h 1 (a' s)⁻¹ (Real.log (q : ℝ)) d)).2 _ J T
  intro s _
  have hs := ha' s
  simp only [normalizationFactor, NNReal.coe_inv, NNReal.coe_one]
  field_simp

end Langlands.Endoscopy.Weighted
