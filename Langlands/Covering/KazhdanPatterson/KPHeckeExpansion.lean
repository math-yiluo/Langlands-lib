import Langlands.Covering.KazhdanPatterson.KPHeckeMoment

/-! # Two spectral expansions before Hecke separation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Automorphic Langlands.Unramified

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- Outside a finite set, equality of local eigencharacters implies equality of the
Euler polynomials of the supplied cuspidal system and a system for `D`. -/
def KPHeckeEulerCompatibility {C : PositiveRankCuspidalClass K}
    (s : SpectralSystem (FinitePlace K) C.rank) (V : Finset (FinitePlace K))
    {R : {v // v ∉ V} → Type} [∀ w, Semiring (R w)] [∀ w, Algebra ℂ (R w)]
    (χ₀ χ : ∀ w, R w →ₐ[ℂ] ℂ) (D : IsobaricData K) : Prop :=
  ∃ u : SpectralSystem (FinitePlace K) D.rank, IsobaricData.HasSpectralSystem.{0, 0} D u ∧
    ∀ᶠ v in cofinite, ∀ (hv : v ∉ V) (hs : v ∉ s.exceptional) (hu : v ∉ u.exceptional),
      χ ⟨v, hv⟩ = χ₀ ⟨v, hv⟩ → s.eulerPolynomial v hs = u.eulerPolynomial v hu

/-- At one norm and one choice of ramified and infinite tests, compare all terms
on the cover (`X` for the discrete part, `J` for proper Levi terms) against the
linear terms grouped by isobaric datum. `P` selects the desired discrete fibre. -/
def KPHeckeExpansion (C : PositiveRankCuspidalClass K) (V : Finset (FinitePlace K))
    (X : Type) (P : X → Prop) (a : Option {x // P x} → ℂ) : Prop :=
  let W := {v // v ∉ V}
  let D₀ := IsobaricData.ofCuspidal C
  ∃ (J : Type) (R : W → Type) (_ : ∀ w, Semiring (R w)) (_ : ∀ w, Algebra ℂ (R w))
    (χ : (X ⊕ J) ⊕ IsobaricData K → ∀ w, R w →ₐ[ℂ] ℂ)
    (b : X ⊕ J → ℂ) (l : IsobaricData K → ℂ)
    (s : SpectralSystem (FinitePlace K) C.rank),
    PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} C s ∧
    -l D₀ = a none ∧ (∀ x : {x // P x}, b (.inl x.val) = a (some x)) ∧
    (∀ x, P x → ∀ w, χ (.inl (.inl x)) w = χ (.inr D₀) w) ∧
    (∀ x, b (.inl x) ≠ 0 → (∀ w, χ (.inl (.inl x)) w = χ (.inr D₀) w) → P x) ∧
    (∀ j, b (.inr j) ≠ 0 → ∃ D : IsobaricData K, Multiset.card D ≠ 1 ∧
      KPHeckeEulerCompatibility (C := C) s V (χ (.inr D₀)) (χ (.inl (.inr j))) D) ∧
    (∀ D, l D ≠ 0 → KPHeckeEulerCompatibility (C := C) s V (χ (.inr D₀)) (χ (.inr D)) D) ∧
    (∀ w (h : R w), ∃ B : ℝ, ∀ k, ‖χ k w h‖ ≤ B) ∧
    (∀ w (h : R w), ∃ h' : R w, ∀ k, χ k w h' = starRingEnd ℂ (χ k w h)) ∧
    ∀ (T : Finset W) (h : ∀ w, R w), ∃ z : ℂ,
      HasSum (fun k => b k * ∏ w ∈ T, χ (.inl k) w (h w)) z ∧
      HasSum (fun D => l D * ∏ w ∈ T, χ (.inr D) w (h w)) z

set_option maxHeartbeats 1000000 in
/-- Move the linear terms to the left and retain precisely the nonzero auxiliary
terms outside the prescribed indices. -/
theorem KPHeckeExpansion.toMoment {C : PositiveRankCuspidalClass K} {V : Finset (FinitePlace K)}
    {X : Type} {P : X → Prop} {a : Option {x // P x} → ℂ}
    (ha : KPHeckeExpansion C V X P a) : KPHeckeMoment C V a := by
  classical
  obtain ⟨J, R, sr, alg, χ, b, l, s, hs, hl, hx, hp, hq, hj, hd, hb, hc, h⟩ := ha
  let _ := sr
  let _ := alg
  let D₀ := IsobaricData.ofCuspidal C
  let I := (X ⊕ J) ⊕ IsobaricData K
  let c : I → ℂ := Sum.elim b (fun D => -l D)
  let i : Option {x // P x} → I := fun k => Option.elim k (.inr D₀) (fun x => .inl (.inl x.val))
  have hi : Function.Injective i := by
    rintro (_ | x) (_ | y) he <;> simp [i] at he ⊢
    exact Subtype.ext (Sum.inl.inj (Sum.inl.inj he))
  let Y := {k : I // k ∉ Set.range i ∧ c k ≠ 0}
  let e : Option {x // P x} ⊕ Y → I := Sum.elim i Subtype.val
  have he : Function.Injective e := by
    rintro (x | x) (y | y) heq
    · exact congrArg Sum.inl (hi heq)
    · exact (y.property.1 ⟨x, heq⟩).elim
    · exact (x.property.1 ⟨y, heq.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext heq)
  refine ⟨Y, R, sr, alg, χ ∘ e, fun y => c y.val, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | x) w
    · rfl
    · exact hp x.val x.property w
  · rintro ⟨(x | j) | D, hn, hnz⟩
    · left
      by_contra! hsame
      exact hn ⟨some ⟨x, hq x hnz hsame⟩, rfl⟩
    · right
      obtain ⟨D, hcard, u, hu, heul⟩ := hj j hnz
      exact ⟨D, s, u, fun hD => hcard (by rw [hD]; rfl), hs, hu, heul⟩
    · right
      obtain ⟨u, hu, heul⟩ := hd D (fun hz => hnz (by change -l D = 0; rw [hz, neg_zero]))
      exact ⟨D, s, u, fun hD => hn ⟨none, congrArg Sum.inr hD.symm⟩, hs, hu, heul⟩
  · intro w g
    obtain ⟨B, hB⟩ := hb w g
    exact ⟨B, fun k => hB (e k)⟩
  · intro w g
    obtain ⟨g', hg'⟩ := hc w g
    exact ⟨g', fun k => hg' (e k)⟩
  · intro T g
    obtain ⟨z, hcov, hlin⟩ := h T g
    let term (k : I) := c k * ∏ w ∈ T, χ k w (g w)
    have hneg : HasSum (term ∘ Sum.inr) (-z) := by
      simpa only [Function.comp_def, term, c, Sum.elim_inr, neg_mul] using hlin.neg
    have hz := HasSum.sum (f := term) hcov hneg
    rw [add_neg_cancel] at hz
    have hz' : HasSum (term ∘ e) 0 := by
      refine (he.hasSum_iff ?_).mpr hz
      intro k hk
      have hzero : c k = 0 := by
        by_contra hnz
        have hn : k ∉ Set.range i := by
          rintro ⟨x, rfl⟩
          exact hk ⟨.inl x, rfl⟩
        exact hk ⟨.inr ⟨k, hn, hnz⟩, rfl⟩
      exact (congrArg (· * _) hzero).trans (zero_mul _)
    refine hz'.congr_fun ?_
    rintro ((_ | x) | y)
    · exact congrArg (· * _) hl.symm
    · exact congrArg (· * _) (hx x).symm
    · rfl

end Langlands.KazhdanPatterson
