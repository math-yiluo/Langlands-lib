# Proof: the twisted trace on the left ideal of an idempotent

The module `Langlands.RingTheory.TwistedTraceIdempotentProof` proves the
statement `Langlands.TwistedTraceIdempotentStatement` (module
`Langlands.RingTheory.TwistedTraceIdempotentStatement`) by the theorem
`Langlands.twistedTraceIdempotent`, with the universe parameter `u` of the
statement free.

## Setting

`B` is a ring, `θ : B →+* B` a ring endomorphism and `p` an idempotent;
`B p = Submodule.span B {p}`, and `p₀ = ⟨p, _⟩` denotes `p` as an element of
`B p`. Two facts are used throughout (lemmas of the module):

- `idempotent_smul_self_span`: `p • p₀ = p₀`, as `p * p = p`;
- `eq_smul_idempotent_span`: every `w ∈ B p` is `(w : B) • p₀`, as
  `w * p = w` (`mul_eq_self_of_mem_span_singleton`).

## The four clauses

1. `exists_semilinear_span_idempotent`: for `x = θ p * c * p`, the map
   `y ↦ θ(y) * x` sends `B p` into `B p` (as
   `θ y * x = (θ y * θ p * c) * p`), is additive and `θ`-semilinear
   (`θ(a * y) * x = θ a * (θ y * x)`). On `b * p` it gives
   `θ b * (θ p * x) = θ b * x`, because `θ p * x = θ(p * p) * c * p = x`.
2. `semilinear_span_idempotent`: for a `θ`-semilinear `φ`,
   `φ(p₀) = φ(p • p₀) = θ p • φ(p₀)`; writing `φ(p₀) = a * p` (it lies in
   `B p`) gives `φ(p₀) = θ p * a * p`. And `⟨b * p, _⟩ = b • p₀`, so
   `φ(b * p) = θ b * φ(p₀)`.
3. `twistedTrace_span_idempotent`: the one-element family made of `p₀` and
   the inclusion `B p → B` is a dual family of `B p`
   (`span_singleton_dualFamily`, module
   `Langlands.RingTheory.TwistedHattoriStallingsTrace.DualFamily`). By the
   independence of the family (`twistedTraceOfFamily_eq_twistedTrace`, module
   `Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily`), the
   trace is the class of the single term `φ(p₀)`. The projectivity instance is
   the one given in the statement,
   `projective_span_singleton_of_isIdempotentElem hp`.
4. `linearMap_span_idempotent`: for `y = p * c * q`, the right
   multiplication `w ↦ w * y` maps `B p` into `B q`
   (`w * y = (w * p * c) * q`) and is `B`-linear. Conversely, for a
   `B`-linear `f : B p → B q`, `f(p₀) = f(p • p₀) = p * f(p₀)`, and writing
   `f(p₀) = a * q` gives `f(p₀) = p * a * q`; and `f(w) = f((w : B) • p₀) =
   w * f(p₀)`. Only the idempotence of `p` is used in this clause.

## Sources

The untwisted case (the endomorphisms of `B p` are right multiplications by
elements of `p B p`, and the Hattori–Stallings trace of right multiplication
by `x` is the class of `x`) is part of the theory of the Hattori–Stallings
trace: A. Hattori, *Rank element of a projective module*, Nagoya Math. J. 25
(1965), 113–120; J. Stallings, *Centerless groups — an algebraic formulation
of Gottlieb's theorem*, Topology 4 (1965), 129–134; H. Bass, *Euler
characteristics and characters of discrete groups*, Invent. Math. 35 (1976),
155–196 (sections on traces of endomorphisms of finitely generated projective
modules). These papers are cited without page numbers. The twisted statement is the direct generalization, with the
computations above.
