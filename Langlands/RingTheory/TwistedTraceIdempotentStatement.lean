import Langlands.RingTheory.TwistedHattoriStallingsTrace

/-!
# Statement: the twisted trace on the left ideal of an idempotent

For an idempotent `p` of a ring `B` with a ring endomorphism `θ`, the `θ`-semilinear
endomorphisms of the left ideal `B p = Submodule.span B {p}` are the maps `b p ↦ θ(b) x` with
`x ∈ θ(p) B p`, and the twisted trace of such a map is the class of `x`; the `B`-linear maps
`B p → B q` are the right multiplications by the elements of `p B q`. The file states these and
does not prove them.
-/

namespace Langlands

universe u

/-- Idempotent corners:

1. for an idempotent `p` and `x ∈ θ(p) B p`, there is a `θ`-semilinear endomorphism `φ` of
   `B p` with `φ (b p) = θ(b) x` for all `b ∈ B` (the map `b p ↦ θ(b) x` is well defined);
2. every `θ`-semilinear endomorphism `φ` of `B p` is of this form with `x = φ(p)`:
   `φ(p) ∈ θ(p) B p` and `φ (b p) = θ(b) φ(p)` for all `b`;
3. the twisted trace of a `θ`-semilinear endomorphism `φ` of `B p` is the class of `φ(p)` in
   `B_θ` (`B p` is finitely generated, and projective by
   `projective_span_singleton_of_isIdempotentElem`);
4. for idempotents `p` and `q`, the right multiplication `w ↦ w y` by `y ∈ p B q` is a
   `B`-linear map `B p → B q`, and every `B`-linear `f : B p → B q` is the right multiplication
   by `f(p) ∈ p B q`. -/
def TwistedTraceIdempotentStatement : Prop :=
  (∀ (B : Type u) [Ring B] (θ : B →+* B) (p : B), IsIdempotentElem p →
      ∀ x : B, (∃ c : B, x = θ p * c * p) →
      ∃ φ : Submodule.span B {p} →ₛₗ[θ] Submodule.span B {p}, ∀ b : B,
        (φ ⟨b * p, Submodule.smul_mem _ b (Submodule.mem_span_singleton_self p)⟩ : B) =
          θ b * x) ∧
  (∀ (B : Type u) [Ring B] (θ : B →+* B) (p : B), IsIdempotentElem p →
      ∀ φ : Submodule.span B {p} →ₛₗ[θ] Submodule.span B {p},
        (∃ c : B, (φ ⟨p, Submodule.mem_span_singleton_self p⟩ : B) = θ p * c * p) ∧
        ∀ b : B,
          (φ ⟨b * p, Submodule.smul_mem _ b (Submodule.mem_span_singleton_self p)⟩ : B) =
            θ b * (φ ⟨p, Submodule.mem_span_singleton_self p⟩ : B)) ∧
  (∀ (B : Type u) [Ring B] (θ : B →+* B) (p : B) (hp : IsIdempotentElem p)
      (φ : Submodule.span B {p} →ₛₗ[θ] Submodule.span B {p}),
      haveI := projective_span_singleton_of_isIdempotentElem hp
      twistedTrace φ =
        TwistedCocentre.mk θ (φ ⟨p, Submodule.mem_span_singleton_self p⟩ : B)) ∧
  (∀ (B : Type u) [Ring B] (p q : B), IsIdempotentElem p → IsIdempotentElem q →
      (∀ y : B, (∃ c : B, y = p * c * q) →
        ∃ f : Submodule.span B {p} →ₗ[B] Submodule.span B {q},
          ∀ w : Submodule.span B {p}, (f w : B) = (w : B) * y) ∧
      (∀ f : Submodule.span B {p} →ₗ[B] Submodule.span B {q},
        (∃ c : B, (f ⟨p, Submodule.mem_span_singleton_self p⟩ : B) = p * c * q) ∧
        ∀ w : Submodule.span B {p},
          (f w : B) = (w : B) * (f ⟨p, Submodule.mem_span_singleton_self p⟩ : B)))

end Langlands
