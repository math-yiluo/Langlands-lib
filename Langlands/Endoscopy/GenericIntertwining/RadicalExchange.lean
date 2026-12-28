import Langlands.Endoscopy.GenericIntertwining.AdjointKernel
import Langlands.Representation.Plancherel.CovariantIwasawaExchange
import Langlands.Endoscopy.GenericIntertwining.FlatPicture

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal ComplexConjugate

namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic
open Aubert.General Plancherel Plancherel.OppositeIntertwiningHermitianAdjunction

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {M K : Subgroup G}
    [MeasurableSpace M] {P Q : LeviParabolic M}
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

/-- Common radical coordinates and their two complementary slices. The three
product measure identities and the Levi Jacobians refer to these very slices. -/
structure RadicalExchange (K : Subgroup G) (P Q : LeviParabolic M)
    [MeasurableSpace P.N] [MeasurableSpace Q.N]
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] [MeasurableSpace (WeylQuotient Q.N P.N 1)]
    (μM : Measure M) (μP : Measure P.N) (μQ : Measure Q.N)
    (ν₀ : Measure Z) (ν : Measure X) (ν' : Measure Y)
    (ξ : Measure (WeylQuotient P.N Q.N 1)) (ξ' : Measure (WeylQuotient Q.N P.N 1)) where
  splitP : ∀ p : P.P, (p : G) ∈ K → (P.split.projection p : G) ∈ K
  splitQ : ∀ p : Q.P, (p : G) ∈ K → (Q.split.projection p : G) ∈ K
  source : IsUnimodularModulus P.N P.closed
  target : IsUnimodularModulus Q.N Q.closed
  massP : μP {u : P.N | (u : G) ∈ K} = 1
  massQ : μQ {u : Q.N | (u : G) ∈ K} = 1
  massM : μM {m : M | (m : G) ∈ K} = 1
  common : Z → G
  mem : ∀ z, common z ∈ P.N ⊓ Q.N
  front : P.MeasuredSlice Q ν ξ
  back : Q.MeasuredSlice P ν' ξ'
  ha : Measurable common
  hb : Measurable fun x => (front.point x : G)
  hc : Measurable fun y => (back.point y : G)
  hab : μQ.map Subtype.val = (ν₀.prod ν).map fun p => common p.1 * (front.point p.2 : G)
  hba : μQ.map Subtype.val = (ν.prod ν₀).map fun p => (front.point p.1 : G) * common p.2
  hac : μP.map Subtype.val = (ν₀.prod ν').map fun p => common p.1 * (back.point p.2 : G)
  δ : M → ℝ≥0
  cV : M → ℝ≥0
  ρ : M → ℝ≥0
  measurable : Measurable fun m => (δ m : ℝ≥0∞)
  mul : ∀ m m', δ (m * m') = δ m * δ m'
  compact : ∀ m : M, (m : G) ∈ K → δ m = 1
  radical : ∀ (m : M) (F : G → ℝ≥0∞), Measurable F →
    ∫⁻ u : Q.N, F ((m : G)⁻¹ * u * m) ∂μQ = δ m * ∫⁻ u : Q.N, F u ∂μQ
  slice : ∀ (m : M) (F : G → ℝ≥0∞), Measurable F →
    ∫⁻ x, F ((m : G)⁻¹ * (front.point x : G) * m) ∂ν =
      cV m * ∫⁻ x, F (front.point x) ∂ν
  ratio : ∀ m, ρ m * cV m = δ m
  half : ∀ m : M, conj (P.toParabolic.half.toMonoidHom ⟨m, P.split.levi_le m.2⟩ : ℂ) *
    (Q.toParabolic.half.toMonoidHom ⟨m, Q.split.levi_le m.2⟩ : ℂ) = ((ρ m : ℝ) : ℂ)

variable [SecondCountableTopology G] [BorelSpace G] [BorelSpace M]
    [MeasurableSpace P.N] [BorelSpace P.N] [MeasurableSpace Q.N] [BorelSpace Q.N]
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] [MeasurableSpace (WeylQuotient Q.N P.N 1)]
    {μM : Measure M} [SFinite μM] [μM.IsMulLeftInvariant] [μM.IsMulRightInvariant]
    {μP : Measure P.N} [SFinite μP] [μP.IsMulLeftInvariant]
    {μQ : Measure Q.N} [SFinite μQ] [μQ.IsMulLeftInvariant] [μQ.IsMulRightInvariant]
    {ν₀ : Measure Z} {ν : Measure X} {ν' : Measure Y} [SFinite ν₀] [SFinite ν] [SFinite ν']
    {ξ : Measure (WeylQuotient P.N Q.N 1)} {ξ' : Measure (WeylQuotient Q.N P.N 1)}
    {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ M V}
    {χ χ' : M →* ℂˣ}

/-- Compact adjunction for two realized common-Levi integrals. The common
radical need not be trivial. Pointwise absolute convergence suffices. -/
theorem RadicalExchange.pairing (r : RadicalExchange K P Q μM μP μQ ν₀ ν ν' ξ ξ')
    (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hPK : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val)
    (hQK : ∀ g : G, ∃ (p : Q.P) (k : K), g = p.val * k.val)
    (b : InvariantPositiveForm π) (hs : IsSmooth π)
    (ho : IsOpen (χ.ker : Set M)) (ho' : IsOpen (χ'.ker : Set M))
    (hχ : ∀ m, conj (χ m : ℂ) * (χ' m : ℂ) = 1)
    {J : (P.toParabolic.ind (twist χ π)).IntertwiningMap (Q.toParabolic.ind (twist χ π))}
    {J' : (Q.toParabolic.ind (twist χ' π)).IntertwiningMap (P.toParabolic.ind (twist χ' π))}
    (hj : P.Realizes Q (twist χ π) ξ J) (hj' : Q.Realizes P (twist χ' π) ξ' J')
    (f : P.toParabolic.sections (twist χ π)) (g : Q.toParabolic.sections (twist χ' π)) :
    ∫ k in (K : Set G), b.inner (Q.toParabolic.eval _ (J f) k) (Q.toParabolic.eval _ g k) ∂μ =
      ∫ k in (K : Set G), b.inner (P.toParabolic.eval _ f k) (P.toParabolic.eval _ (J' g) k) ∂μ := by
  have : SecondCountableTopology P.N := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology Q.N := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨L, hL⟩ := adjointKernel.fixed b f g
  have hmeas := (LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant L.isOpen
    (adjointKernel b f g) hL).measurable
  have hf := adjointKernel.forward b f g hs ho r.target r.front hj
  have hg := adjointKernel.backward b f g hs ho' r.source r.back hj'
  have hint := CovariantIwasawaExchange.integrable_coordinates (μ := μ) (ν := ν)
    r.hb L.isOpen hK hKc (adjointKernel b f g) hL (fun k _ => (hf k).1)
  let O : OpenSubgroup G := ⟨K, hK⟩
  have hex := CovariantIwasawaExchange.integral_exchange_covariant (μ := μ) (μM := μM)
    (μU := μP) (μU' := μQ) (ν₀ := ν₀) (ν := ν) (ν' := ν')
    hK P.split.levi_le_normalizer (exists_levi_unipotent_compact P.split O hPK)
    ((semidirect_compact_split_iff P.split K).mpr r.splitP) r.massP
    Q.split.levi_le_normalizer (exists_levi_unipotent_compact Q.split O hQK)
    ((semidirect_compact_split_iff Q.split K).mpr r.splitQ) r.massQ r.massM
    r.ha r.hb r.hc r.hab r.hba r.hac r.δ r.cV r.ρ r.measurable r.mul r.compact
    r.radical r.slice r.ratio (adjointKernel b f g) hmeas
    (fun m k => by rw [adjointKernel.levi b f g hs hχ, r.half])
    (fun z => adjointKernel.common b f g r.source r.target _ (r.mem z)) hint
  calc
    _ = ∫ k in (K : Set G), ∫ x, adjointKernel b f g ((r.front.point x : G) * k) ∂ν ∂μ :=
      setIntegral_congr_fun hK.measurableSet fun k _ => (hf k).2.symm
    _ = ∫ k in (K : Set G), ∫ y, adjointKernel b f g ((r.back.point y : G) * k) ∂ν' ∂μ := hex
    _ = _ := setIntegral_congr_fun hK.measurableSet fun k _ => (hg k).2

end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
