import Langlands.Covering.KazhdanPatterson.KPHeckeExpansion
import Langlands.BaseChange.UnramifiedHecke
import Langlands.Global.CompletionPadic
import Langlands.Representation.Unramified.TwistedHeckeScalars

/-! # A comparison with spherical Hecke variables and simultaneous Satake parameters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Automorphic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- The parameter family has the Euler factors of the datum `D` almost everywhere. -/
def KPHasIsobaricParameters {r : ℕ} {V : Finset (FinitePlace K)}
    (D : IsobaricData K) (u : {v // v ∉ V} → Eigenvalues (r + 1)) : Prop :=
  ∃ t : SpectralSystem (FinitePlace K) D.rank, IsobaricData.HasSpectralSystem.{0, 0} D t ∧
    ∀ᶠ v in cofinite, ∀ (hv : v ∉ V) (ht : v ∉ t.exceptional),
      (u ⟨v, hv⟩).eulerPolynomial = t.eulerPolynomial v ht

set_option maxHeartbeats 1500000 in
/-- Compare two spectral sums for all spherical Hecke tests. The linear terms
are indexed by isobaric data, the covering terms by discrete indices `X` and
proper Levi indices `J`. The family `A` specifies the cuspidal terms for which
the local Satake parameters and the associated covering fibres are prescribed. -/
def KPSatakeExpansion (V : Finset (FinitePlace K)) (r : ℕ)
    {q : {v // v ∉ V} → ℕ} [∀ w, Fact (q w).Prime]
    (F : ∀ w, PadicField.{0} (q w)) {X : Type}
    (b : X → ℂ) (l : IsobaricData K → ℂ) {A : Type*}
    (C : A → PositiveRankCuspidalClass K)
    (p : A → {v // v ∉ V} → Eigenvalues (r + 1)) (L : A → X → Prop) : Prop :=
  let W := {v // v ∉ V}
  let H := fun w : W => SphericalHeckeAlgebra (F w) r
  ∃ (J : Type) (d : J → ℂ) (u : (X ⊕ J) ⊕ IsobaricData K → W → Eigenvalues (r + 1))
    (χ : (X ⊕ J) ⊕ IsobaricData K → ∀ w : W,
      SphericalHeckeAlgebra (F w) r →ₐ[ℂ] ℂ),
    (∀ k (w : W), IsSatakeCharacter (F w) r (u k w) (χ k w)) ∧
    (∀ i, u (.inr (IsobaricData.ofCuspidal (C i))) = p i) ∧
    (∀ i x, L i x → u (.inl (.inl x)) = p i) ∧
    (∀ i x, b x ≠ 0 → u (.inl (.inl x)) = p i → L i x) ∧
    (∀ j, d j ≠ 0 → ∃ D : IsobaricData K, Multiset.card D ≠ 1 ∧
      KPHasIsobaricParameters (V := V) D (u (.inl (.inr j)))) ∧
    (∀ D, l D ≠ 0 → KPHasIsobaricParameters (V := V) D (u (.inr D))) ∧
    (∀ w (h : H w), ∃ B : ℝ, ∀ k, ‖χ k w h‖ ≤ B) ∧
    (∀ w (h : H w), ∃ h' : H w, ∀ k, χ k w h' = starRingEnd ℂ (χ k w h)) ∧
    ∀ (T : Finset W) (h : ∀ w, H w), ∃ z : ℂ,
      HasSum (fun k => Sum.elim b d k * ∏ w ∈ T, χ (.inl k) w (h w)) z ∧
      HasSum (fun D => l D * ∏ w ∈ T, χ (.inr D) w (h w)) z

private theorem satake_eq_iff {q : ℕ} [Fact q.Prime] {F : PadicField.{0} q} {r : ℕ}
    {u v : Eigenvalues (r + 1)} {χ ψ : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ}
    (hc : IsSatakeCharacter F r u χ) (hp : IsSatakeCharacter F r v ψ) :
    χ = ψ ↔ u = v := by
  constructor
  · intro h
    apply eq_of_standardHeckeScalar_eq F
    intro j
    rw [← hc j, h, hp j]
  · rintro rfl
    exact IsSatakeCharacter.unique hc hp

set_option maxHeartbeats 1300000 in
/-- A member of the specified cuspidal family gives the two Hecke expansions
with Euler compatibility and the prescribed signed coefficients. -/
theorem KPSatakeExpansion.specialize {V : Finset (FinitePlace K)} {r : ℕ}
    {q : {v // v ∉ V} → ℕ} [∀ w, Fact (q w).Prime]
    {F : ∀ w, PadicField.{0} (q w)} {X : Type}
    {b : X → ℂ} {l : IsobaricData K → ℂ} {A : Type*}
    {C : A → PositiveRankCuspidalClass K}
    {p : A → {v // v ∉ V} → Eigenvalues (r + 1)} {L : A → X → Prop}
    (h : KPSatakeExpansion V r F b l C p L) (i : A)
    (s : SpectralSystem (FinitePlace K) (C i).rank)
    (hs : PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} (C i) s)
    (hp : ∀ w : {v // v ∉ V}, ∀ hw : w.val ∉ s.exceptional,
      (p i w).eulerPolynomial = s.eulerPolynomial w.val hw)
    {a : Option {x // L i x} → ℂ}
    (hlin : -l (IsobaricData.ofCuspidal (C i)) = a none)
    (hcov : ∀ x : {x // L i x}, b x.val = a (some x)) :
    KPHeckeExpansion (C i) V X (L i) a := by
  classical
  obtain ⟨J, d, u, χ, hχ, hl, hf, hg, hj, hd, hb, hc, hsum⟩ := h
  let D₀ := IsobaricData.ofCuspidal (C i)
  have he (k : (X ⊕ J) ⊕ IsobaricData K) (w : {v // v ∉ V}) :
      χ k w = χ (.inr D₀) w ↔ u k w = p i w := by
    rw [satake_eq_iff (hχ k w) (hχ (.inr D₀) w), show u (.inr D₀) = p i from hl i]
  have heul (k : (X ⊕ J) ⊕ IsobaricData K) (D : IsobaricData K)
      (hu : KPHasIsobaricParameters (V := V) D (u k)) :
      KPHeckeEulerCompatibility (C := C i) s V (χ (.inr D₀)) (χ k) D := by
    obtain ⟨t, ht, htu⟩ := hu
    refine ⟨t, ht, ?_⟩
    filter_upwards [htu] with v hv hV hs' ht' hEq
    exact (hp ⟨v, hV⟩ hs').symm.trans
      ((congrArg Eigenvalues.eulerPolynomial ((he k ⟨v, hV⟩).mp hEq)).symm.trans (hv hV ht'))
  refine ⟨J, fun w => SphericalHeckeAlgebra (F w) r,
    fun _ => inferInstance, fun _ => inferInstance, χ, Sum.elim b d, l, s, hs, hlin,
    hcov, ?_, ?_, ?_, fun D hD => heul _ D (hd D hD), hb, hc, hsum⟩
  · exact fun x hx w => (he _ w).mpr (congrFun (hf i x hx) w)
  · exact fun x hx hx' => hg i x hx (funext fun w => (he _ w).mp (hx' w))
  · intro j hne
    obtain ⟨D, hcard, hD⟩ := hj j hne
    exact ⟨D, hcard, heul _ D hD⟩

/-- The comparison for the given number field with its actual local spherical algebras. -/
abbrev KPFiniteSatakeExpansion (V : Finset (FinitePlace K)) (r : ℕ) {X : Type}
    (b : X → ℂ) (l : IsobaricData K → ℂ) {A : Type*}
    (C : A → PositiveRankCuspidalClass K)
    (p : A → {v // v ∉ V} → Eigenvalues (r + 1)) (L : A → X → Prop) : Prop :=
  KPSatakeExpansion (q := fun w => CompletionPadic.residuePrime w.val) V r
    (fun w => CompletionPadic.padicField w.val) b l C p L

end Langlands.KazhdanPatterson
