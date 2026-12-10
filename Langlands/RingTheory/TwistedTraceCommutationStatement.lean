import Langlands.RingTheory.TwistedHattoriStallingsTrace

/-!
# Statement: the trace property of the twisted Hattori–Stallings trace

For finitely generated projective left `B`-modules `P` and `Q`, a `B`-linear `f : P → Q` and a
`θ`-semilinear `g : Q → P`, the `θ`-semilinear endomorphisms `g ∘ f` of `P` and `f ∘ g` of `Q`
have the same twisted trace. The file states this and does not prove it.
-/

namespace Langlands

universe u v w

/-- The trace property: `tr_θ(g ∘ f) = tr_θ(f ∘ g)` for `B`-linear `f : P → Q` and
`θ`-semilinear `g : Q → P`, `P` and `Q` finitely generated projective. -/
def TwistedTraceCommutationStatement : Prop :=
  ∀ (B : Type u) [Ring B] (θ : B →+* B)
    (P : Type v) [AddCommGroup P] [Module B P] [Module.Finite B P] [Module.Projective B P]
    (Q : Type w) [AddCommGroup Q] [Module B Q] [Module.Finite B Q] [Module.Projective B Q]
    (f : P →ₗ[B] Q) (g : Q →ₛₗ[θ] P),
    twistedTrace (g.comp f : P →ₛₗ[θ] P) = twistedTrace (f.comp g : Q →ₛₗ[θ] Q)

end Langlands
