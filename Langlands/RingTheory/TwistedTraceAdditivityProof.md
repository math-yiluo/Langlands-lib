# Proof: additivity of the twisted Hattori–Stallings trace

The module `Langlands.RingTheory.TwistedTraceAdditivityProof` proves the
statement `Langlands.TwistedTraceAdditivityStatement` (module
`Langlands.RingTheory.TwistedTraceAdditivityStatement`) by the theorem
`Langlands.twistedTraceAdditivity`, with the universe parameters `u`, `v`,
`w` of the statement free.

## The statement

Three clauses, for a ring `B` with a ring endomorphism `θ` and finitely
generated projective left `B`-modules:

1. `twistedTrace (φ + ψ) = twistedTrace φ + twistedTrace ψ`;
2. for `φ` on `P₁ × P₂` with `φ x = (φ₁ x.1, φ₂ x.2)`,
   `twistedTrace φ = twistedTrace φ₁ + twistedTrace φ₂`;
3. for a central `z` and `ψ x = z • φ x`,
   `twistedTrace ψ = TwistedCocentre.centralMul θ z hz (twistedTrace φ)`.

## The proof

Each clause is a lemma of the module
`Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily`:

1. `twistedTrace_add`: with the chosen family `(x_i, f_i)`,
   `Σ_i f_i((φ + ψ)(x_i)) = Σ_i f_i(φ(x_i)) + Σ_i f_i(ψ(x_i))`, and the
   class map is additive.
2. `twistedTrace_prod`: the trace of `φ` is computed, by the independence of
   the family (`twistedTraceOfFamily_eq_twistedTrace`), with the dual family
   of `P₁ × P₂` indexed by `Fin n₁ ⊕ Fin n₂` that `prod_dualFamily` (module
   `Langlands.RingTheory.TwistedHattoriStallingsTrace.DualFamily`) builds from
   the chosen families of `P₁` and `P₂`: the elements `(x₁ i, 0)` with the
   forms `f₁ i ∘ fst` and `(0, x₂ j)` with `f₂ j ∘ snd`. Its terms are
   `f₁ i (φ₁ (x₁ i))` and `f₂ j (φ₂ (x₂ j))`, and the sum over the sum type
   splits into the two traces.
3. `twistedTrace_eq_centralMul`: with the chosen family,
   `Σ_i f_i(z • φ(x_i)) = z * Σ_i f_i(φ(x_i))` by the linearity of the
   `f_i`, and `centralMul` sends the class of `c` to the class of `z * c`.
   Only the centrality of `z` is used; `θ z = z` is not needed.

## Sources

For `θ = id`, the additivity of the Hattori–Stallings trace: A. Hattori, *Rank element of a projective module*, Nagoya Math. J. 25
(1965), 113–120; J. Stallings, *Centerless groups — an algebraic formulation
of Gottlieb's theorem*, Topology 4 (1965), 129–134; H. Bass, *Euler
characteristics and characters of discrete groups*, Invent. Math. 35 (1976),
155–196 (sections on traces of endomorphisms of finitely generated projective
modules). These papers are cited without page numbers. The
twisted statement is the direct generalization.
