# Corrections for finite sums of stable weighted rows

This local lemma concerns the stable comparison in Arthur, *A stable
trace formula III*, §3, pp. 34–38, (3.5)–(3.7), as used for singular
inputs in *A stable trace formula I*, §6, pp. 86–87. It retains the
intermediate terms when a test factor is unrestricted. The regular germ
method is that of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, III.7.4, pp. 401–405.

## The correction space

Over a nonarchimedean local field of characteristic zero fix a source Levi
inclusion \(L:M\to X\), a germ centre \(D\) and a stable source \(R\) on
\(M\). Use the identity twist for the ordinary case. Write \(r_i\) for the
stable row of \(R\). It sums the normalized orbital evaluations over the
rational representatives of the stable class, with coefficient one and
the fixed Haar coordinates, neutral quotient measures and square-root
discriminants. Write \(u\) for the ordinary Shalika projection of \(D\),
\(B\) for the stable source distributions over its semisimple fibre, and
\(N\) for the parameter filter at \(D\) restricted to ambient regular
indices.

`stableGermCorrections L D R` is the complex span of the following pairs
\((b,h)\) specified by `StableGermCorrectionTerm`. Here \(b\) is linear
on the full algebraic distribution space and \(h\) is a function of the
regular index.

* An orbital quotient test \(q\) gives \((\delta\mapsto\delta(q),0)\).
* Take `StableInputs` with Levi source \(R\) and a system \(Z\). Use
  \(I=S.\mathrm{integral}(Z)\), the invariant weighted integral minus the
  smaller stable transfers with the coefficients of `stableWeighted`.
  Assume `D.Expansion` on stable equisingular inputs with ambient centre,
  top map \(g\), and intermediate sum \(A\) of `StableGermTerm` composites
  at \(Z\). For an ambient quotient test \(f\), take
  \[
  b(\delta)=I(\delta)(f),\qquad h(i)=g(r_i)(f)+A(r_i)(f).
  \]
  One can instead take \(h(i)=g(r_i)(f)\) when \(f\) belongs to the
  common kernel of the ambient stable rows and `LocalInductionHypotheses`
  hold for `StabilityAssertion P` and `StableGermAssertion Q` on the
  selected domains. The intermediate terms use stability at strictly
  larger Levis and stable germ values at prior triplets.

## Conclusions

`StableGermCorrectionStatement` places each ambient regular \(r_i\) in
`stableSourceGeom M R`. For every pair in the span it gives
\[
 b(r_i)-h(i)=b(u(r_i))\qquad\text{eventually in }N.
\]
A quotient test \(q\) on \(M\) satisfies \(r_i(q)=b(r_i)-h(i)\) eventually
in \(N\) if and only if \(\delta(q)=b(\delta)\) for all \(\delta\in B\).
If two pairs have the same first component on `stableSourceGeom M R`,
their second components agree eventually in \(N\). Thus choices of
extensions off that space do not affect the correction germ.

The expansions are hypotheses. No general vanishing of the corrections,
regular stability at the current pair, or global theorem is assumed.
