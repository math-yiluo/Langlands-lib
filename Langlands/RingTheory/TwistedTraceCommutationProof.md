# Proof: the trace property of the twisted Hattori–Stallings trace

The module `Langlands.RingTheory.TwistedTraceCommutationProof` proves the
statement `Langlands.TwistedTraceCommutationStatement` (module
`Langlands.RingTheory.TwistedTraceCommutationStatement`) by the theorem
`Langlands.twistedTraceCommutation`, with the universe parameters `u`, `v`,
`w` of the statement free.

## The statement

For finitely generated projective left `B`-modules `P` and `Q`, a
`B`-linear `f : P → Q` and a `θ`-semilinear `g : Q → P`:
`twistedTrace (g.comp f) = twistedTrace (f.comp g)`.

## The proof

The theorem is `twistedTrace_comp_comm` (module
`Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily`), the
computation `twistedTraceOfFamily_comp_eq_comp` applied to the families
`(x_i, f_i)` and `(y_j, g_j)` chosen by `FiniteDualFamily.choose` for `P`
and `Q`:

- `f_i(g(f(x_i))) = Σ_j θ(g_j(f(x_i))) * f_i(g(y_j))` (expand
  `f(x_i) = Σ_j g_j(f(x_i)) • y_j` and use the semilinearity of `g`), whose
  class in `B_θ` is that of `Σ_j f_i(g(y_j)) * g_j(f(x_i))`;
- summing over `i` and exchanging the sums,
  `Σ_i f_i(g(y_j)) * g_j(f(x_i)) = g_j(f(Σ_i f_i(g(y_j)) • x_i)) = g_j(f(g(y_j)))`,
  by the linearity of `g_j ∘ f` and the dual family property of `(x_i, f_i)`.

So the class of `Σ_i f_i(g(f(x_i)))`, the trace of `g ∘ f`, equals the class
of `Σ_j g_j(f(g(y_j)))`, the trace of `f ∘ g`.

## Sources

For `θ = id`, the trace property `tr(g f) = tr(f g)` of the
Hattori–Stallings trace: A. Hattori, *Rank element of a projective module*, Nagoya Math. J. 25
(1965), 113–120; J. Stallings, *Centerless groups — an algebraic formulation
of Gottlieb's theorem*, Topology 4 (1965), 129–134; H. Bass, *Euler
characteristics and characters of discrete groups*, Invent. Math. 35 (1976),
155–196 (sections on traces of endomorphisms of finitely generated projective
modules). These papers are cited without page numbers. The twisted statement, with one map linear and
the other semilinear, is the direct generalization.
