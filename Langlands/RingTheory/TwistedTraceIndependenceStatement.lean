import Langlands.RingTheory.TwistedHattoriStallingsTrace

/-!
# Statement: the twisted Hattori–Stallings trace does not depend on the dual family

For a ring `B`, a ring endomorphism `θ` of `B`, a finitely generated projective left `B`-module
`P` and a `θ`-semilinear endomorphism `φ` of `P`, the class of `Σ_i f_i(φ(x_i))` in the twisted
cocentre `B_θ` is the same for every finite family `x_i ∈ P`, `f_i ∈ Hom_B(P, B)` with
`x = Σ_i f_i(x) • x_i` for all `x`; equivalently, it equals `Langlands.twistedTrace φ`, which is
defined with one chosen family. The file states this and does not prove it.
-/

namespace Langlands

universe u v w

/-- Independence of the presentation: for every finite family `x_i ∈ P`, `f_i : P →ₗ[B] B`,
indexed by a finite type `ι`, with `Σ_i f_i(y) • x_i = y` for all `y ∈ P`, the class of
`Σ_i f_i(φ(x_i))` in `B_θ` is the twisted trace `tr_θ(φ)`. -/
def TwistedTraceIndependenceStatement : Prop :=
  ∀ (B : Type u) [Ring B] (θ : B →+* B) (P : Type v) [AddCommGroup P] [Module B P]
    [Module.Finite B P] [Module.Projective B P] (φ : P →ₛₗ[θ] P)
    (ι : Type w) [Fintype ι] (x : ι → P) (f : ι → (P →ₗ[B] B)),
    (∀ y : P, ∑ i, f i y • x i = y) → twistedTraceOfFamily x f φ = twistedTrace φ

end Langlands
