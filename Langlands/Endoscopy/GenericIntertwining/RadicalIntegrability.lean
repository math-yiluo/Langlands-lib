import Langlands.Endoscopy.GenericIntertwining.RadicalExchange

/-! # Absolute convergence in both radical coordinate systems -/

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal ComplexConjugate

namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic
open Aubert.General Plancherel Plancherel.OppositeIntertwiningHermitianAdjunction
open Plancherel.CovariantIwasawaExchange

universe u

/-- Existence of geometric exchange data for two specified quotient measures.
No representation, parameter or intertwining operator enters this condition. -/
inductive HasRadicalExchange {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G]
    {M : Subgroup G} (K : Subgroup G) (P Q : LeviParabolic M)
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] [MeasurableSpace (WeylQuotient Q.N P.N 1)]
    (ξ : Measure (WeylQuotient P.N Q.N 1)) (ξ' : Measure (WeylQuotient Q.N P.N 1)) : Prop where
  | of_exchange [MeasurableSpace M] [BorelSpace M]
      [MeasurableSpace P.N] [BorelSpace P.N] [MeasurableSpace Q.N] [BorelSpace Q.N]
      {Z X Y : Type u} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
      {μM : Measure M} [SFinite μM] [μM.IsMulLeftInvariant] [μM.IsMulRightInvariant]
      {μP : Measure P.N} [SFinite μP] [μP.IsMulLeftInvariant]
      {μQ : Measure Q.N} [SFinite μQ] [μQ.IsMulLeftInvariant] [μQ.IsMulRightInvariant]
      {ν₀ : Measure Z} {ν : Measure X} {ν' : Measure Y} [SFinite ν₀] [SFinite ν] [SFinite ν']
      (r : RadicalExchange K P Q μM μP μQ ν₀ ν ν' ξ ξ')

section Cutoff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {U : Subgroup G} [MeasurableSpace U] [BorelSpace U] {μU : Measure U}
    {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {ν₀ : Measure Z} [SFinite ν₀] {ν : Measure X} [SFinite ν]
    {a : Z → G} {b : X → G}

private theorem drop_common (ha : Measurable a) (hb : Measurable b)
    (hab : μU.map Subtype.val = (ν₀.prod ν).map fun p => a p.1 * b p.2)
    {φ Ψ : G → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ y, ∫⁻ z, φ (a z * y) ∂ν₀ = 1)
    (hΨ : Measurable Ψ) (hΨa : ∀ z y, Ψ (a z * y) = Ψ y) (k : G) :
    ∫⁻ u : U, Ψ ((u : G) * k) * φ ((u : G) * k) ∂μU = ∫⁻ x, Ψ (b x * k) ∂ν := by
  have hm : Measurable fun p : Z × X => a p.1 * b p.2 :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  have hf : Measurable fun g : G => Ψ (g * k) * φ (g * k) :=
    (hΨ.mul hφ).comp (measurable_id.mul_const k)
  rw [lintegral_eq_of_map_eq hm hab _ hf]
  rw [lintegral_prod_symm' (fun p : Z × X =>
    Ψ (a p.1 * b p.2 * k) * φ (a p.1 * b p.2 * k)) (hf.comp hm)]
  refine lintegral_congr fun x => ?_
  simp only [mul_assoc, hΨa]
  have hmeas : Measurable (fun z => φ (a z * (b x * k))) :=
    hφ.comp (ha.mul_const (b x * k))
  rw [lintegral_const_mul _ hmeas, hφ1, mul_one]

end Cutoff

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {M K : Subgroup G}
    [MeasurableSpace M] {P Q : LeviParabolic M}
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

variable [SecondCountableTopology G] [BorelSpace G] [BorelSpace M]
    [MeasurableSpace P.N] [BorelSpace P.N] [MeasurableSpace Q.N] [BorelSpace Q.N]
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] [MeasurableSpace (WeylQuotient Q.N P.N 1)]
    {μM : Measure M} [SFinite μM] [μM.IsMulLeftInvariant] [μM.IsMulRightInvariant]
    {μP : Measure P.N} [SFinite μP] [μP.IsMulLeftInvariant]
    {μQ : Measure Q.N} [SFinite μQ] [μQ.IsMulLeftInvariant] [μQ.IsMulRightInvariant]
    {ν₀ : Measure Z} {ν : Measure X} {ν' : Measure Y} [SFinite ν₀] [SFinite ν] [SFinite ν']
    {ξ : Measure (WeylQuotient P.N Q.N 1)} {ξ' : Measure (WeylQuotient Q.N P.N 1)}
    {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]

namespace RadicalExchange

variable (r : RadicalExchange K P Q μM μP μQ ν₀ ν ν' ξ ξ')
    (hK : IsOpen (K : Set G))
    (hPK : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val)
    (hQK : ∀ g : G, ∃ (p : Q.P) (k : K), g = p.val * k.val)

include hK hPK hQK

/-- The exchange preserves nonnegative integrals, including infinite ones. -/
theorem lintegral (Ψ : G → ℝ≥0∞) (hΨ : Measurable Ψ)
    (hΨM : ∀ (m : M) (x : G), Ψ ((m : G) * x) = r.ρ m * Ψ x)
    (hΨa : ∀ z x, Ψ (r.common z * x) = Ψ x) :
    ∫⁻ k in (K : Set G), ∫⁻ x, Ψ ((r.front.point x : G) * k) ∂ν ∂μ =
      ∫⁻ k in (K : Set G), ∫⁻ y, Ψ ((r.back.point y : G) * k) ∂ν' ∂μ := by
  have : SecondCountableTopology P.N := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology Q.N := TopologicalSpace.Subtype.secondCountableTopology _
  let O : OpenSubgroup G := ⟨K, hK⟩
  have hP := exists_levi_unipotent_compact P.split O hPK
  have hQ := exists_levi_unipotent_compact Q.split O hQK
  have hp := (semidirect_compact_split_iff P.split K).mpr r.splitP
  have hq := (semidirect_compact_split_iff Q.split K).mpr r.splitQ
  let φ := covariantCutoff K ν (fun x => (r.front.point x : G)) μM r.δ
  have hφ : Measurable φ := measurable_covariantCutoff _ _ _ _ hK.measurableSet r.hb r.measurable
  have hφ1 : ∀ y, ∫⁻ z, φ (r.common z * y) ∂ν₀ = 1 := fun y =>
    lintegral_covariantCutoff _ _ _ _ _ _ _ hK.measurableSet r.ha r.hb r.measurable
      r.mul r.compact r.hba hQ hq r.massQ r.massM r.radical y
  have hinv (m : M) (x : G) : Ψ ((m : G) * x) * φ ((m : G) * x) = Ψ x * φ x := by
    have he : r.ρ m * r.cV m * r.δ m⁻¹ = 1 := by
      rw [r.ratio, ← r.mul, mul_inv_cancel, r.compact 1 K.one_mem]
    rw [hΨM, show φ ((m : G) * x) = _ from
      covariantCutoff_mul _ _ _ _ r.mul r.cV r.slice hK.measurableSet m x]
    calc
      _ = ↑(r.ρ m * r.cV m * r.δ m⁻¹) * (Ψ x * φ x) := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul]
        dsimp only [φ]
        ac_rfl
      _ = _ := by rw [he, ENNReal.coe_one, one_mul]
  have hex := LeviInvariantIwasawaExchange.lintegral_exchange (μ := μ) hK
    P.split.levi_le_normalizer hP hp r.massP Q.split.levi_le_normalizer hQ hq r.massQ
    r.massM (fun x => Ψ x * φ x) (hΨ.mul hφ) hinv
  simpa only [drop_common r.ha r.hb r.hab hφ hφ1 hΨ hΨa,
    drop_common r.ha r.hc r.hac hφ hφ1 hΨ hΨa] using hex

/-- Joint absolute convergence transfers from the forward radical chart to the reverse one. -/
theorem integrable_back (Ψ : G → ℂ) (hΨ : Measurable Ψ)
    (hΨM : ∀ (m : M) (x : G), Ψ ((m : G) * x) = ((r.ρ m : ℝ) : ℂ) * Ψ x)
    (hΨa : ∀ z x, Ψ (r.common z * x) = Ψ x)
    (hi : Integrable (fun p : G × X => Ψ ((r.front.point p.2 : G) * p.1))
      ((μ.restrict (K : Set G)).prod ν)) :
    Integrable (fun p : G × Y => Ψ ((r.back.point p.2 : G) * p.1))
      ((μ.restrict (K : Set G)).prod ν') := by
  have hf : Measurable fun p : G × X => Ψ ((r.front.point p.2 : G) * p.1) :=
    hΨ.comp ((r.hb.comp measurable_snd).mul measurable_fst)
  have hb : Measurable fun p : G × Y => Ψ ((r.back.point p.2 : G) * p.1) :=
    hΨ.comp ((r.hc.comp measurable_snd).mul measurable_fst)
  have hm (m : M) (x : G) : ‖Ψ ((m : G) * x)‖ₑ = r.ρ m * ‖Ψ x‖ₑ := by
    rw [hΨM, enorm_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (r.ρ m).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have he := r.lintegral (μ := μ) hK hPK hQK _ hΨ.enorm hm (fun z x => by simp only [hΨa])
  refine ⟨hb.aestronglyMeasurable, ?_⟩
  have h := hi.2
  unfold HasFiniteIntegral at h ⊢
  rw [lintegral_prod _ hf.enorm.aemeasurable] at h
  rw [lintegral_prod _ hb.enorm.aemeasurable, ← he]
  exact h

variable [IsFiniteMeasureOnCompacts μ] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ M V} {χ χ' : M →* ℂˣ}

/-- On the forward realization locus, the forward pairing is an absolutely
convergent joint integral in the *reverse* coordinates. -/
theorem forward_pairing (hKc : IsCompact (K : Set G))
    (b : InvariantPositiveForm π) (hs : IsSmooth π)
    (ho : IsOpen (χ.ker : Set M)) (hχ : ∀ m, conj (χ m : ℂ) * (χ' m : ℂ) = 1)
    {J : (P.toParabolic.ind (twist χ π)).IntertwiningMap (Q.toParabolic.ind (twist χ π))}
    (hj : P.Realizes Q (twist χ π) ξ J)
    (f : P.toParabolic.sections (twist χ π)) (g : Q.toParabolic.sections (twist χ' π)) :
    Integrable (fun p : G × Y => adjointKernel b f g ((r.back.point p.2 : G) * p.1))
        ((μ.restrict (K : Set G)).prod ν') ∧
      (∫ p : G × Y, adjointKernel b f g ((r.back.point p.2 : G) * p.1)
        ∂(μ.restrict (K : Set G)).prod ν') =
      ∫ k in (K : Set G), b.inner (Q.toParabolic.eval _ (J f) k) (Q.toParabolic.eval _ g k) ∂μ := by
  have : SecondCountableTopology P.N := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology Q.N := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨L, hL⟩ := adjointKernel.fixed b f g
  have hmeas := (LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant L.isOpen
    (adjointKernel b f g) hL).measurable
  have hf := adjointKernel.forward b f g hs ho r.target r.front hj
  have hint := integrable_coordinates (μ := μ) (ν := ν)
    r.hb L.isOpen hK hKc (adjointKernel b f g) hL (fun k _ => (hf k).1)
  have hlevi (m : M) (k : G) : adjointKernel b f g ((m : G) * k) =
      ((r.ρ m : ℝ) : ℂ) * adjointKernel b f g k := by
    rw [adjointKernel.levi b f g hs hχ, r.half]
  have hcommon := fun z => adjointKernel.common b f g r.source r.target _ (r.mem z)
  have hi := r.integrable_back hK hPK hQK _ hmeas hlevi hcommon hint
  let O : OpenSubgroup G := ⟨K, hK⟩
  have hex := integral_exchange_covariant (μ := μ) (μM := μM)
    (μU := μP) (μU' := μQ) (ν₀ := ν₀) (ν := ν) (ν' := ν')
    hK P.split.levi_le_normalizer (exists_levi_unipotent_compact P.split O hPK)
    ((semidirect_compact_split_iff P.split K).mpr r.splitP) r.massP
    Q.split.levi_le_normalizer (exists_levi_unipotent_compact Q.split O hQK)
    ((semidirect_compact_split_iff Q.split K).mpr r.splitQ) r.massQ r.massM
    r.ha r.hb r.hc r.hab r.hba r.hac r.δ r.cV r.ρ r.measurable r.mul r.compact
    r.radical r.slice r.ratio (adjointKernel b f g) hmeas hlevi hcommon hint
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, ← hex]
  exact setIntegral_congr_fun hK.measurableSet fun k _ => (hf k).2

omit hPK hQK [BorelSpace M] [BorelSpace P.N] [BorelSpace Q.N]
    [SFinite μM] [μM.IsMulLeftInvariant] [μM.IsMulRightInvariant]
    [SFinite μP] [μP.IsMulLeftInvariant] [SFinite μQ] [μQ.IsMulLeftInvariant]
    [μQ.IsMulRightInvariant] [SFinite ν₀] [SFinite ν] [μ.IsMulLeftInvariant] in
/-- On the reverse realization locus the same joint integral gives the
reverse pairing directly. -/
theorem backward_pairing (hKc : IsCompact (K : Set G))
    (b : InvariantPositiveForm π) (hs : IsSmooth π) (ho : IsOpen (χ'.ker : Set M))
    {J : (Q.toParabolic.ind (twist χ' π)).IntertwiningMap (P.toParabolic.ind (twist χ' π))}
    (hj : Q.Realizes P (twist χ' π) ξ' J)
    (f : P.toParabolic.sections (twist χ π)) (g : Q.toParabolic.sections (twist χ' π)) :
    Integrable (fun p : G × Y => adjointKernel b f g ((r.back.point p.2 : G) * p.1))
        ((μ.restrict (K : Set G)).prod ν') ∧
      (∫ p : G × Y, adjointKernel b f g ((r.back.point p.2 : G) * p.1)
        ∂(μ.restrict (K : Set G)).prod ν') =
      ∫ k in (K : Set G), b.inner (P.toParabolic.eval _ f k) (P.toParabolic.eval _ (J g) k) ∂μ := by
  obtain ⟨L, hL⟩ := adjointKernel.fixed b f g
  have hg := adjointKernel.backward b f g hs ho r.source r.back hj
  have hi := integrable_coordinates (μ := μ) (ν := ν')
    r.hc L.isOpen hK hKc (adjointKernel b f g) hL (fun k _ => (hg k).1)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact setIntegral_congr_fun hK.measurableSet fun k _ => (hg k).2

end RadicalExchange
end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
