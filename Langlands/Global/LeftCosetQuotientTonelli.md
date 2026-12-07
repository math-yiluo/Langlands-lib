# Tonelli and right translation on a discrete quotient

Let \(H\) be a second countable topological group with its Borel structure,
\(\Gamma \le H\) a discrete subgroup, and \(\Gamma\backslash H\) the space of
left cosets (`LeftCosetSpace Γ`). For a measure \(\nu\) on \(H\),
`discreteQuotientMeasure Γ hΓ ν` is the push-forward to \(\Gamma\backslash H\)
of the restriction of \(\nu\) to the Borel fundamental domain
`fundamentalDomain Γ hΓ` (`quotientMeasure`). A function on the quotient is
evaluated at the representative `q.out` of a coset \(q\).

## Statements

- `lintegral_comp_out_lintegral_swap`: let \(\nu\) and \(\mu\) be s-finite
  measures on \(H\) and on a measurable space \(K\), and let
  \(G : H \times K \to [0,\infty]\) be jointly measurable with
  \(G(\gamma g, \kappa) = G(g, \kappa)\) for \(\gamma \in \Gamma\). Then
  \[
    \int_{\Gamma\backslash H} \int_K G(q_{\mathrm{out}}, \kappa)\, d\mu(\kappa)\,
      dq
    = \int_K \int_{\Gamma\backslash H} G(q_{\mathrm{out}}, \kappa)\, dq\,
      d\mu(\kappa),
  \]
  with \(dq\) the measure `discreteQuotientMeasure Γ hΓ ν`.
- `lintegral_comp_out_mul_right`: let \(\nu'\) be a measure on
  \(\Gamma\backslash H\) preserved by right translation by \(g\)
  (`rightTranslate Γ g`), and let \(f : H \to [0,\infty]\) be measurable and
  left \(\Gamma\)-invariant. Then
  \(\int f(q_{\mathrm{out}}\, g)\, d\nu'(q) = \int f(q_{\mathrm{out}})\,
  d\nu'(q)\).

## Proofs

For the first statement, both sides are integrals of left
\(\Gamma\)-invariant functions at representatives. Since such a function
takes the same value at \(x\) and at the representative of the coset of \(x\)
(`apply_out_mk`), and is measurable on the quotient (`measurable_comp_out`),
the push-forward turns each quotient integral into an integral over the
fundamental domain for \(\nu\) restricted to it. The two iterated integrals
over \(H \times K\) agree by Tonelli's theorem for s-finite measures
(`lintegral_lintegral_swap`).

For the second statement, the representative of the coset of
\(q_{\mathrm{out}}\, g\) is \(\gamma\, q_{\mathrm{out}}\, g\) for some
\(\gamma \in \Gamma\) (`exists_out_mk_eq_mul`). So
\(f(q_{\mathrm{out}}\, g)\) is the value of \(q \mapsto f(q_{\mathrm{out}})\)
at the translated coset. The statement then follows from the invariance of
\(\nu'\) under right translation.

`LeftCosetSpace.measurePreserving_rightTranslate_haarQuotientMeasure` gives the
invariance hypothesis for the Haar quotient measure of a group whose Haar
measure is right invariant.
