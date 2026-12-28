# The ambient logarithmic estimate by Weyl integration

`DiscriminantIntegrability.ambient` proves the ambient estimate for one group
and one power from the corresponding Cartan estimate and
[`OrbitalBoundStatement`](OrbitalBound.md). The argument uses the
[Weyl integration formula](Weyl.md) with coherent measures.

## Measures and multipliers

`pairing_exists` chooses a rational maximal torus and a pinning after base change
to the algebraic closure. `InvariantFormExistence.exists_invariantForm` supplies
a symmetric, nondegenerate invariant form there.
`exists_pairing_of_baseChange` with an empty family of prescribed values gives
a rational invariant pairing. This descent requires only the existence of a
suitable form over the extension.

Choose a nontrivial unitary additive character and a group Haar measure.
`measures_exist` uses `orbitMeasures` to choose the coherent orbit measures.
The auxiliary `Kernel` has zero `iHat`, since the Weyl formula and orbital
bound use only the pairing and measures. `RegularProof.regular` supplies
a normalization, and `cartans` gives a finite family of representatives.

Write \(D\) for the Lie algebra discriminant and \(d=|D|^{1/2}\) for
`lieDiscriminantFactor`. Let \(w=\max(1,-\log|D|)^n\) on the regular semisimple
locus and zero off it. The functions `weight` and `quotient` are \(w\) and
\(q=w/d\), respectively, using division in \(\mathbb R\) with \(0/0=0\).
The regularity and discriminant invariance lemmas give \(q(gX)=q(X)\) for the
adjoint action. On the open regular semisimple locus, \(d\) is locally constant
by `RegularProof.regular`, so \(|D|=d^2\) and \(q\) are locally constant there.
This proves measurability together with the extension by zero.

## A bound independent of the truncation

Fix a Schwartz–Bruhat test \(f\). By `Kernel.J_bounded`, the one-Cartan
orbital bound and finiteness of the representatives give a constant \(c>0\)
that bounds \(|J(X,f)|\) at every regular point. On the Cartan through a
regular point \(y\), let \(S\) be the topological support of \(J(\cdot,f)\)
restricted to that Cartan. It is compact by `Kernel.J_cartan_hasCompactSupport`
and `CartanProper.cartanProperness`.

`cartan_bound` considers a multiplier \(h\) with \(|h|\le q\). Almost every
Cartan point \(z\) is regular with the same torus as \(y\), hence also the
same Cartan. Coherence gives \(b(z)=b(y)\) by `WeylDensity.b_eq_of_cartan_eq`,
where \(a,b\) are the ambient and toral normalization factors. Thus

\[
 \left|\frac{b(z)}a d(z)J(z,f)h(z)\right|
 \le \frac{b(y)}a c\,\mathbf 1_S(z)w(z).
\]

Indeed the left side vanishes off \(S\), and on \(S\) one uses
\(d(z)|h(z)|\le w(z)\). The helper `cancel_factor` includes the case \(d=0\).
The assumed Cartan estimate makes the right side integrable for the self-dual
Cartan measure. `weyl_bound` sums the integral bounds with the reciprocal Weyl
orders to bound the norm of any corresponding Weyl sum independently of \(h\).

## Exhaustion on a compact open set

For compact open \(U\), take \(f=\mathbf 1_U\). For real \(R\) let
\(E_R=\{X:q(X)\le R\}\) and \(h_R=\mathbf 1_{E_R}q\), viewed as complex valued.
It is invariant, locally constant on the regular semisimple locus and zero outside
that locus. The product \(f h_R\) is integrable because it is bounded on a set of
finite measure and vanishes elsewhere. `integrableOn_clopen` therefore applies
`weyl` to this product. The uniform estimate bounds
\(\int_{E_R}q\,d(\mathrm{d}X|_U)\) independently of \(R\) for the self-dual
measure \(\mathrm{d}X\). The measurable sublevels eventually contain each point.
`AECover.integrable_of_integral_bounded_of_nonneg_ae` gives integrability of
\(q\) on \(U\) by nonnegativity.

Finally, `CompactOpenExhaustion.exists_superset` puts the given compact set in
a compact open additive subgroup. Restriction to the compact set and uniqueness
of additive Haar measure up to a finite scalar give the asserted estimate.
