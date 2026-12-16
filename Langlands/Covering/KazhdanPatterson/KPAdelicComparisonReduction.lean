import Langlands.Covering.KazhdanPatterson.KPTracePlaceTwist
import Langlands.Covering.KazhdanPatterson.KPTraceCoverData

/-! # Reduction to summable trace comparisons on adelic covers -/

noncomputable section
namespace Langlands.KazhdanPatterson
open IsDedekindDomain NumberField JacquetLanglands
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear (scalar determinant)
open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [Fintype (rootsOfUnity n F)]

private def ProductsFor (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) : Prop :=
  ∀ (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c)))) (ω : Fˣ →* ℂˣ),
    (∀ a : Fˣ, a ^ n = 1 → ω a = 1) → (∀ z : Fˣ, ‖(ω z : ℂ)‖ = 1) →
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
    π.IsIrreducible → IsSquareIntegrable π → HasScalarCharacter π scalar ω →
  ∃ (χ : Fˣ →* ℂˣ) (τ : SmoothRep.{0,0,0} ℂ (GeneralLinear r F))
    (hs : IsSquareIntegrable τ.representation),
    IsOpen (χ.ker : Set Fˣ) ∧ (∀ a : Fˣ, a ^ n = 1 → χ a = 1) ∧
    Nonempty ((twist (χ.comp determinant) π).Equiv τ.representation) ∧
    HasKPStarTraceProducts hn κ H c D ε τ.representation hs.isAdmissible

private theorem productsAtPairing (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (A : ℤ → Type) (hc : ∀ c, A c →
      (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (p : ∀ c, A c → ((typeASteinbergProjection r F).ker →* rootsOfUnity n F))
    (e : ∀ c, A c → FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hg : ∀ (c : ℤ) (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
        (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
      ∀ ε, ∃ a : A c, p c a = ψ ∧ e c a = ε)
    (hp : ∀ c a, ProductsFor hn H c
      (steinbergKPCocycle (hc c a) (p c a) n hn (fun z => Subtype.ext z.property) H 0) (e c a)) :
    KPStarProductsAtPairing r n hn H := by
  intro c hcentral ψ hψ κ D ε
  obtain ⟨a, h₁, h₂⟩ := hg c ψ hψ ε
  subst ψ ε
  exact hp c a D

end

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)


/-- Data at one free place of the adelic comparison. -/
structure Component (v : HeightOneSpectrum (𝓞 K)) where
  D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))
  π : SmoothRep.{0,0,0} ℂ (GeneralLinear (r+1) ((HeightOneSpectrum.adicAbv K v).Completion))
  hs : IsSquareIntegrable π.representation
  hi : π.representation.IsIrreducible
  ω : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ →* ℂˣ
  hact : HasScalarCharacter π.representation scalar ω
  hω : ∀ z : rootsOfUnity n ((HeightOneSpectrum.adicAbv K v).Completion), ω z.val = 1

/-- Use the local kernel and coefficient characters determined by the adelic data. -/
def tracePlace {v : HeightOneSpectrum (𝓞 K)} (t : C.Component v) : KPTracePlace r n c where
  F := (HeightOneSpectrum.adicAbv K v).Completion
  charZero := charZero_of_injective_algebraMap (algebraMap K ((HeightOneSpectrum.adicAbv K v).Completion)).injective
  roots := Fintype.ofFinite _
  hn := kpFinitePlace_natCast_ne_zero v
  hζ := KTheory.primitiveRoots_finitePlaceCompletion_nonempty hζ v
  H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
  hH := Or.inr rfl
  hc := C.hc (.inl v)
  ψ := kpFinitePlaceKernelCharacter hζ v C.ρ
  hψ := WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff
  D := t.D
  ε := kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
  π := t.π
  hs := t.hs
  hi := t.hi
  ω := t.ω
  hact := t.hact
  hω := t.hω

/-- Normalized spectral sums on auxiliary finite places with and without `v`. -/
def Paired {v : HeightOneSpectrum (𝓞 K)} (t : C.Component v) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (u : V → HeightOneSpectrum (𝓞 K)) (a : ∀ i, C.Component (u i)),
    let B : Option V → KPTracePlace r n c := fun i => i.elim (C.tracePlace t) (fun j => C.tracePlace (a j))
    ∃ (S ι : Type) (b : S → ∀ j : V, (B (some j)).Term) (d : ι → ∀ j, (B j).Term),
      KPTracePlace.Comparison (fun j => B (some j)) b ∧ KPTracePlace.Comparison B d

set_option maxHeartbeats 1800000 in
theorem starProducts {v : HeightOneSpectrum (𝓞 K)} (t : C.Component v) (h : C.Paired t) :
    letI := Fintype.ofFinite (rootsOfUnity n ((HeightOneSpectrum.adicAbv K v).Completion))
    HasKPStarTraceProducts (kpFinitePlace_natCast_ne_zero v)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c t.D
      (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property) t.π.representation t.hs.isAdmissible := by
  obtain ⟨V, f, u, a, S, ι, b, d, hb, hd⟩ := h
  exact KPTracePlace.unrestrictedComparison
    (fun i : Option V => i.elim (C.tracePlace t) (fun j => C.tracePlace (a j))) b d hb hd

/-- The input allows a determinant twist and a change of representation model. -/
def Realizes (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))
    (ω : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ →* ℂˣ), (∀ a : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ, a ^ n = 1 → ω a = 1) → (∀ z, ‖(ω z : ℂ)‖ = 1) →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear (r+1) ((HeightOneSpectrum.adicAbv K v).Completion)) W),
      π.IsIrreducible → IsSquareIntegrable π → HasScalarCharacter π scalar ω →
    ∃ (χ : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ →* ℂˣ) (t : C.Component v), t.D = D ∧ IsOpen (χ.ker : Set ((HeightOneSpectrum.adicAbv K v).Completion)ˣ) ∧
      (∀ a : ((HeightOneSpectrum.adicAbv K v).Completion)ˣ, a ^ n = 1 → χ a = 1) ∧
      Nonempty ((twist (χ.comp determinant) π).Equiv t.π.representation) ∧ C.Paired t

private theorem productsFor (v : HeightOneSpectrum (𝓞 K)) (h : C.Realizes v) :
    letI := Fintype.ofFinite (rootsOfUnity n ((HeightOneSpectrum.adicAbv K v).Completion))
    ProductsFor (kpFinitePlace_natCast_ne_zero v) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
      c (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
      (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property) := by
  let := Fintype.ofFinite (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)
  intro D ω hω hu W _ _ π hi hs hact
  obtain ⟨χ, t, rfl, ho, hχ, e, hp⟩ := h D ω hω hu W π hi hs hact
  exact ⟨χ, t.π, t.hs, ho, hχ, e, C.starProducts t hp⟩

end KPTraceCoverData

/-- Paired normalized spectral comparisons at the finite places in rank and degree above one. -/
def KPAdelicPairedComparisonsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)),
    1 < n → ∀ r : ℕ, 1 < r+1 → ∀ (c : ℤ) (C : KPTraceCoverData hζ (r+1) c), C.Realizes v

/-- Reduction from arbitrary local fields and prescribed central characters. -/
def KPAdelicComparisonReductionStatement : Prop :=
  KPAdelicPairedComparisonsStatement → KPSquareIntegrableLiftExistenceStatement

private theorem completionProducts (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
    (hn : 1 < n) (r : ℕ) (hr : 1 < r+1) (h : KPAdelicPairedComparisonsStatement) :
    letI := Fintype.ofFinite (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)
    KPStarProductsAtPairing (r+1) n (kpFinitePlace_natCast_ne_zero v)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) := by
  let := Fintype.ofFinite (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)
  exact productsAtPairing (r := r+1) (kpFinitePlace_natCast_ne_zero v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (KPTraceCoverData hζ (r+1))
    (fun _ C => C.hc (.inl v)) (fun _ C => kpFinitePlaceKernelCharacter hζ v C.ρ)
    (fun _ C => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)
    (kpTraceCoverDataExistence K n hζ v (r+1) hr)
    (fun c C => C.productsFor v (h K n hζ v hn r hr c C))

theorem kpAdelicComparisonReduction : KPAdelicComparisonReductionStatement := by
  intro h
  refine kpCompletionStarReduction ?_
  intro K _ _ _ n _ hζ v hn r hr
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ r =>
    have heq : WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v =
        (KTheory.hilbertNormResiduePairing
          (KTheory.primitiveRoots_finitePlaceCompletion_nonempty hζ v))⁻¹ := by
      apply inv_eq_iff_eq_inv.mp
      rw [WeilHilbertSymbol.kpFinitePlaceHilbertPairing, inv_inv, kpFinitePlaceArithmeticPairing]
    rw [← heq]
    exact completionProducts K n hζ v hn r hr h

end Langlands.KazhdanPatterson
