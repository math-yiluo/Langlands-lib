# Vanishing of the spectral parts

`adelicMultiplierSeparation` proves `AdelicMultiplierSeparationStatement`.
It implements the argument of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. II, X.5.4, pp. 1212–1213, assuming
the stated actions on the set of tests.

## Infinitesimal characters

Fix \(f\in E\) and write \(u(\xi)\) for its trace at infinitesimal
character \(\xi\). A nonzero \(u(\xi)\) has a nonzero summand, so some
component with nonzero coefficient and infinitesimal character \(\xi\)
has nonzero trace on \(f\). Semi-finiteness applied to the infinite
compact types of \(f\) therefore bounds the real sizes of all such
\(\xi\) by a common \(R\). They are Hermitian. The global compact
types of \(f\) give \(\sum_\xi |u(\xi)|<\infty\).

Suppose \(u(\nu)\ne 0\). Choose the multiplier \(m\) peaking at \(\nu\)
on this region. Scaling an integrated operator scales its twisted trace
by the same scalar, by linearity of composition with the twist and of
the finite-rank trace. Applying the multiplier \(n\) times gives a test
in \(E\) with traces \(m(\xi)^n u(\xi)\). Their sum is zero for each
\(n\). These terms have norms bounded by \(|u(\xi)|\) and tend to zero
off \(\nu\), while the term at \(\nu\) is constant. Dominated
convergence for series gives \(u(\nu)=0\), a contradiction.

## Outside characters

Fix \(\nu\) and \(V\) as in the second assertion. By
`AdelicSpectrum.hasSum_trace_parts` the trace at \(\nu\) is a sum
over outside characters \(c\), with only finitely many nonzero terms
\(v(c)\) for this \(f\). For every outside Hecke element \(b\), take
the corresponding test \(g\in E\). Its trace at \((\nu,c)\) equals
\(v(c)c(b)\) by the integrated operator identity on precisely the
components contributing to this part. Apply the decomposition to \(g\)
and the first assertion to get \(\sum_c v(c)c(b)=0\). This is the
vanishing of a finite linear combination of algebra homomorphisms,
viewed as linear maps. Their linear independence gives \(v(c)=0\)
for each \(c\).
