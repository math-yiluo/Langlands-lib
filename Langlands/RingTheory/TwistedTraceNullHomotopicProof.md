# Proof: vanishing of a null-homotopic alternating sum of twisted traces

The module `Langlands.RingTheory.TwistedTraceNullHomotopicProof` proves the
statement `Langlands.TwistedTraceNullHomotopicStatement` (module
`Langlands.RingTheory.TwistedTraceNullHomotopicStatement`) by the theorem
`Langlands.twistedTraceNullHomotopic`, with the universe parameters `u`, `v`
of the statement free.

## The statement

`P : ℕ → Type v` are finitely generated projective left `B`-modules,
`t i : P i →ₛₗ[θ] P i`, `d i : P (i+1) →ₗ[B] P i`, `s i : P i →ₗ[B] P (i+1)`,
and `z` is central in `B`. If

1. `s i (t i x) = t (i+1) (s i x)` for `i < N`;
2. on `P 0`: `d 0 (s 0 x) = z • x` if `0 < N`, and `0 = z • x` if `N = 0`;
3. on `P (i+1)`, `i + 1 ≤ N`: `d (i+1) (s (i+1) x) + s i (d i x) = z • x`,
   the first term replaced by `0` when `i + 1 = N`;

then `TwistedCocentre.centralMul θ z hz (Σ_{i=0}^{N} (-1)^i • twistedTrace (t i)) = 0`.

## The proof

Put `A i = twistedTrace (d i ∘ s i ∘ t i)` for `i < N` and `A i = 0` for
`i ≥ N` (in Lean, `(d i).comp ((s i).comp (t i))`). The lemmas used are those
of the module `Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily`:
`twistedTrace_eq_centralMul` (`tr_θ(ψ) = z · tr_θ(φ)` when `ψ x = z • φ x`),
`twistedTrace_add`, `twistedTrace_zero` and the trace property
`twistedTrace_comp_comm`.

- **Index 0.** Composing hypothesis 2 with `t 0`, the map
  `d 0 ∘ s 0 ∘ t 0` (if `0 < N`) or `0` (if `N = 0`) is `z • t 0`, so
  `z · tr_θ(t 0) = A 0` (using `tr_θ(0) = 0` in the second case).
- **The middle terms.** For `i < N`, by the trace property with the linear map
  `s i` and the semilinear map `d i ∘ t (i+1)`,
  `tr_θ(s i ∘ d i ∘ t (i+1)) = tr_θ(d i ∘ t (i+1) ∘ s i)`, and by
  hypothesis 1, `d i ∘ t (i+1) ∘ s i = d i ∘ s i ∘ t i`; so
  `tr_θ(s i ∘ d i ∘ t (i+1)) = A i`.
- **Index i + 1 ≤ N.** Composing hypothesis 3 with `t (i+1)`,
  `z • t (i+1)` is `d (i+1) ∘ s (i+1) ∘ t (i+1) + s i ∘ d i ∘ t (i+1)` if
  `i + 1 < N`, and `s i ∘ d i ∘ t (i+1)` if `i + 1 = N`. By additivity and the
  previous item, `z · tr_θ(t (i+1)) = A (i+1) + A i` in both cases.
- **Telescoping.** By induction on `n ≤ N`,
  `z · Σ_{i=0}^{n} (-1)^i tr_θ(t i) = (-1)^n A n`: the step adds
  `(-1)^(n+1) (A (n+1) + A n)` to `(-1)^n A n`. For `n = N` the right side is
  `(-1)^N A N = 0`, since `A N = 0`.

`z ·` commutes with sums and integer multiples because
`TwistedCocentre.centralMul` is an additive homomorphism. Neither
`d ∘ t = t ∘ d` nor `θ z = z` is used.

## Sources

For `θ = id` the statement says that `z` annihilates the alternating sum of
Hattori–Stallings traces when `z • id` is null-homotopic through a homotopy
commuting with the `t_i`; it is an elementary consequence of the additivity
and the trace property, by the argument above. For the trace itself see
A. Hattori, *Rank element of a projective module*, Nagoya Math. J. 25 (1965),
113–120; J. Stallings, *Centerless groups — an algebraic formulation of
Gottlieb's theorem*, Topology 4 (1965), 129–134; H. Bass, *Euler
characteristics and characters of discrete groups*, Invent. Math. 35 (1976),
155–196, cited without page numbers. Alternating sums of traces of an
automorphism occur in the Lefschetz functions of J.-P. Labesse,
*Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
607–616, §7, Proposition 12 (statement on printed p. 615, proof on
pp. 615–616): for an automorphism `α` of finite order, the function
`f_{α,F}` satisfies `tr(π(α) π(f_{α,F})) = Σ_i (-1)^i tr(α* | H^i(𝔤, K; π ⊗ F̌))`
for every admissible representation `π` of finite length of `G⁺`.
