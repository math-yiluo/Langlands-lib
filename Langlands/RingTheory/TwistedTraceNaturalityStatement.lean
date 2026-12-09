import Langlands.RingTheory.TwistedHattoriStallingsTrace

/-!
# Statement: naturality of the twisted trace under extension of scalars

For a ring homomorphism `u : B →+* B'` and ring endomorphisms `θ` of `B`, `θ'` of `B'` with
`u ∘ θ = θ' ∘ u`, the extension of scalars `Q = B' ⊗_B P` of a finitely generated projective
`P` is finitely generated projective over `B'`; a `θ`-semilinear endomorphism `φ` of `P` has a
unique `θ'`-semilinear extension `φ'` to `Q`, `b' ⊗ x ↦ θ'(b') ⊗ φ(x)`; and `tr_θ'(φ')` is the
image of `tr_θ(φ)` under the map `B_θ → B'_θ'` induced by `u`. The extension of scalars is given
by its universal property (`Langlands.IsExtensionOfScalars`). The file states these and does not
prove them.
-/

namespace Langlands

universe u v u' w'

/-- Naturality of the twisted trace. Let `ι : P → Q` be `u`-semilinear and exhibit `Q` as the
extension of scalars `B' ⊗_B P` (`ι x = 1 ⊗ x`):

1. if `P` is finitely generated projective over `B`, then `Q` is finitely generated projective
   over `B'`;
2. if moreover `u (θ b) = θ' (u b)` for all `b`, every `θ`-semilinear endomorphism `φ` of `P`
   has exactly one `θ'`-semilinear endomorphism `φ'` of `Q` with `φ' (ι x) = ι (φ x)` for all
   `x` (the base change `b' ⊗ x ↦ θ'(b') ⊗ φ(x)`);
3. for such `φ` and `φ'`, `tr_θ'(φ')` is the image of `tr_θ(φ)` under
   `TwistedCocentre.map θ u hu : B_θ → B'_θ'`. -/
def TwistedTraceNaturalityStatement : Prop :=
  (∀ (B : Type u) [Ring B] (B' : Type u') [Ring B'] (u : B →+* B')
      (P : Type v) [AddCommGroup P] [Module B P] [Module.Finite B P] [Module.Projective B P]
      (Q : Type w') [AddCommGroup Q] [Module B' Q] (ι : P →ₛₗ[u] Q),
      IsExtensionOfScalars u ι → Module.Finite B' Q ∧ Module.Projective B' Q) ∧
  (∀ (B : Type u) [Ring B] (θ : B →+* B) (B' : Type u') [Ring B'] (θ' : B' →+* B')
      (u : B →+* B') (_hu : ∀ b : B, u (θ b) = θ' (u b))
      (P : Type v) [AddCommGroup P] [Module B P] [Module.Finite B P] [Module.Projective B P]
      (Q : Type w') [AddCommGroup Q] [Module B' Q] (ι : P →ₛₗ[u] Q),
      IsExtensionOfScalars u ι → ∀ φ : P →ₛₗ[θ] P,
      ∃! φ' : Q →ₛₗ[θ'] Q, ∀ x : P, φ' (ι x) = ι (φ x)) ∧
  (∀ (B : Type u) [Ring B] (θ : B →+* B) (B' : Type u') [Ring B'] (θ' : B' →+* B')
      (u : B →+* B') (hu : ∀ b : B, u (θ b) = θ' (u b))
      (P : Type v) [AddCommGroup P] [Module B P] [Module.Finite B P] [Module.Projective B P]
      (Q : Type w') [AddCommGroup Q] [Module B' Q] [Module.Finite B' Q] [Module.Projective B' Q]
      (ι : P →ₛₗ[u] Q), IsExtensionOfScalars u ι →
      ∀ (φ : P →ₛₗ[θ] P) (φ' : Q →ₛₗ[θ'] Q), (∀ x : P, φ' (ι x) = ι (φ x)) →
      twistedTrace φ' = TwistedCocentre.map θ (u : B →ₙ+* B') hu (twistedTrace φ))

end Langlands
