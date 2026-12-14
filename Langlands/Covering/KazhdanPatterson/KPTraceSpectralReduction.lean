import Langlands.Covering.KazhdanPatterson.KPTraceCutReplacement
import Langlands.Covering.KazhdanPatterson.KPTraceHeckeLimit

/-! # From elliptic Hecke moments to products at the finite places -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic Langlands.HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {I J R : Type} {H : R → Type} [∀ w, Semiring (H w)] [∀ w, Algebra ℂ (H w)]
  {χ : I ⊕ J → (w : R) → H w →ₐ[ℂ] ℂ} {i₀ : I}

/-- Hecke separation data with common normalization and multiplicities for all
families satisfying the local support predicate. -/
structure kpTraceMomentFamily (χ : I ⊕ J → (w : R) → H w →ₐ[ℂ] ℂ) (i₀ : I)
    (B : ℂ) (m : kpTraceFiber χ i₀ → ℕ) {P : Type} [Fintype P]
    {Test : P → Type} (supported : ∀ v, Test v → Prop) (a : ∀ v, Test v → ℂ)
    (b : kpTraceFiber χ i₀ → ∀ v, Test v → ℂ) : Prop where
  nonzero : B ≠ 0
  bound : ∀ w (x : H w), ∃ D : ℝ, ∀ i, ‖χ i w x‖ ≤ D
  conjugate : ∀ w (x : H w), ∃ y : H w, ∀ i, χ i w y = starRingEnd ℂ (χ i w x)
  unique : ∀ i, (∀ w, χ (.inl i) w = χ (.inl i₀) w) → i = i₀
  moments : ∀ d : ∀ v, Test v, (∀ v, supported v (d v)) →
    kpTraceHeckeLimit χ i₀ (∏ v, a v (d v)) (fun j => (m j : ℂ) * (B * ∏ v, b j v (d v)))

variable {B : ℂ} {m : kpTraceFiber χ i₀ → ℕ}

theorem kpTraceMomentFamily.of_replacement {P : Type} [Fintype P] {Test : P → Type}
    {supported : ∀ v, Test v → Prop} {a : ∀ v, Test v → ℂ}
    {b : kpTraceFiber χ i₀ → ∀ v, Test v → ℂ}
    (h : kpTraceMomentFamily χ i₀ B m supported a b)
    (hr : ∀ v (d : Test v), ∃ d', supported v d' ∧ a v d' = a v d ∧ ∀ j, b j v d' = b j v d)
    (d : ∀ v, Test v) :
    Summable (fun j : Σ j, Fin (m j) => ∏ v, b j.1 v (d v)) ∧
      (∏ v, a v (d v)) = B * ∑' j : Σ j, Fin (m j), ∏ v, b j.1 v (d v) := by
  choose d' hs ha hb using fun v => hr v (d v)
  have he := (h.moments d' hs).copies (b := fun j => ∏ v, b j v (d' v)) m h.nonzero
    h.bound h.conjugate h.unique
  simpa only [ha, hb] using he

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r' + 1) c)
  {V : Finset (HeightOneSpectrum (𝓞 K))} {u₀ u₁ : HeightOneSpectrum (𝓞 K)}

set_option quotPrecheck false
local notation "F" => fun v : V => (HeightOneSpectrum.adicAbv K v.1).Completion
local notation "G" => fun v : V => GeneralLinear (r' + 1) ((F) v)
local notation "E" => fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension

set_option maxHeartbeats 2200000 in
/-- For discrete genuine summands, elliptically supported moments suffice to compare
the traces on arbitrary comparison pairs, with each summand repeated according to `m`. -/
theorem kpTraceMomentFamily.comparison (hu : u₀ ≠ u₁)
    {W : V → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v, Representation ℂ ((G) v) (W v)) (hτ : ∀ v, IsAdmissible (τ v))
    (hi : ∀ v, (τ v).IsIrreducible) (ω : ∀ v, ((F) v)ˣ →* ℂˣ)
    [t : ∀ v, TopologicalSpace ((E) v)] [∀ v, IsTopologicalGroup ((E) v)]
    [∀ v, T2Space ((E) v)] [∀ v, LocallyCompactSpace ((E) v)] [∀ v, TotallyDisconnectedSpace ((E) v)]
    {U : kpTraceFiber χ i₀ → V → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]
    (π : ∀ j v, Representation ℂ ((E) v) (U j v)) (hπ : ∀ j v, IsAdmissible (π j v)) :
    letI := C.topology
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant _ _ ν) (X : kpTraceFiber χ i₀ → Submodule ℂ (Lp ℂ 2 ν)),
    (∀ j, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val (X j)) →
    (∀ j v, IsKPL2RightTranslationIsotypic ν hν (π j v)
        (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c C.hc C.ρ C.hJ C.s C.hs) (X j) ∧
      (π j v).IsIrreducible) →
    (∀ v : V, IsHomeomorph ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c C.hc C.ρ C.hJ C.s C.hs).trans
      (kpFinitePlaceTwistedCoverEquiv hζ v.1 c C.hc C.ρ).symm)) →
    letI : ∀ v : V, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v : V, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    letI : ∀ v : V, MeasurableSpace ((E) v) := fun _ => borel _
    haveI : ∀ v : V, BorelSpace ((E) v) := fun _ => ⟨rfl⟩
    letI : ∀ v : V, MeasurableSpace ((F) v)ˣ := fun _ => borel _
    haveI : ∀ v : V, TotallyDisconnectedSpace ((G) v) := fun _ =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
    ∀ (μ : ∀ v, Measure ((G) v)) [∀ v, (μ v).IsHaarMeasure]
      (μt : ∀ v, Measure ((E) v)) [∀ v, (μt v).IsHaarMeasure]
      (μZ : ∀ v, Measure ((F) v)ˣ) (μZt : ∀ v, Measure (Subgroup.center ((E) v))),
    let Test := fun v : V => KPComparisonPair (kpFinitePlace_natCast_ne_zero v.1)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
      (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μZ v) (μZt v) (ω v)
      (v.1 = u₀) (v.1 = u₁)
    kpTraceMomentFamily χ i₀ B m (fun v (d : Test v) => d.HasEllipticSupport)
      (fun v d => Character.distribution (μ v) (τ v) (hτ v) d.f)
      (fun j v d => Character.distribution (μt v) (π j v) (hπ j v) d.ft) →
    ∀ d : ∀ v, Test v,
    Summable (fun i : Σ j, Fin (m j) => ∏ v, Character.distribution (μt v) (π i.1 v) (hπ i.1 v) (d v).ft) ∧
      (∏ v, Character.distribution (μ v) (τ v) (hτ v) (d v).f) =
        B * ∑' i : Σ j, Fin (m j), ∏ v, Character.distribution (μt v) (π i.1 v) (hπ i.1 v) (d v).ft := by
  let := C.topology
  let : ∀ v : V, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v : V, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  let : ∀ v : V, MeasurableSpace ((E) v) := fun _ => borel _
  have : ∀ v : V, BorelSpace ((E) v) := fun _ => ⟨rfl⟩
  let : ∀ v : V, MeasurableSpace ((F) v)ˣ := fun _ => borel _
  have : ∀ v : V, TotallyDisconnectedSpace ((G) v) := fun _ =>
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
  intro ν hν X hX hloc htop μ _ μt _ μZ μZt Test h
  apply h.of_replacement
  intro v d
  obtain ⟨D⟩ := C.exists_twistedSplitting v.val
  have he : D.topology = t v := by
    have ht := (htop v).isQuotientMap.eq_coinduced
    let : TopologicalSpace ((E) v) := D.topology
    exact (C.isHomeomorph_twisted v.val D).isQuotientMap.eq_coinduced.trans ht.symm
  have : CharZero ((F) v) := charZero_of_injective_algebraMap (algebraMap K ((F) v)).injective
  obtain ⟨d', hs, ha, hb⟩ := d.exists_elliptic_replacement (Nat.succ_pos r') D he
    (fun h₁ h₀ => hu (h₀.symm.trans h₁))
  refine ⟨d', hs, ha (μ v) _ (τ v) (hτ v) (hi v), fun j => hb (μt v) _ (π j v) (hπ j v) ?_⟩
  exact kpFinitePlace_genuine_of_isotypic hζ v.val c C.hc C.ρ C.hJ C.s C.hs C.ε.property
    (hX j) (hloc j v).1 (hloc j v).2

end Langlands.KazhdanPatterson
