# Computing the parameter fibre at the identity

`descentIdentity` implements the identification of the unipotent endoscopic
sum in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.8.2, p. 918. The parameter relation is that of VII.1.1,
pp. 749–750, and the change of parameters is VII.1.7(1), p. 764.

## Fibre of a marked class

For each `Origin` $x$, the coordinate $\mu_x$ is presented by $(1,e_x)$.
All the root norms at $1$ equal $1$. Since `ordinary` excludes type 3
roots, `Coordinates.generated` includes every reflection. By `generate`
the connected centralizer Weyl group is therefore the full Weyl group.
For a pair $p$ at $\mu_x$ take the transporter in `Related` to be $1$.
For each $\sigma$ the allowed left correction
$\omega_x(\sigma)\omega_p(\sigma)^{-1}$ then gives the marked cocycle
value. Thus $[p]=[x.p]$.

The proof descends the predicate of having the marked torus coordinate
through `Quot.lift`. The transporter fixes the marked coordinate and acts
by a permutation, so the predicate is invariant in both directions. It
follows that any pair mapping to the identity class must map to the marked
torus coordinate. Injectivity of the torus change forces its own coordinate
to be the marked one. Conversely, preservation of the markings and the
full centralizer in the target give the required class equality.

## Expansion of the linear form

In `Expansion` each `Mark` identifies the distinguished class via `chi`
with the stable orbit of a point of value $1$. Apply the fibre calculation
to each change `norm` using `preserves`. At the source marking, the
parameter `finsum` in `System.Parameters.term` thus evaluates the recursive
`SA` at exactly the lower marking. The weighted map applies the dual of
the chosen lift of stable tests, then the dual of the test transfer, with
scalar `Coefficient.mwCoefficient`.

Unfold `System.Parameters.AE` and split the sum over `Expansion.Index`
as in VII.1.10(3) and its following remark, p. 769. The listed terms
give the transfers just computed. In the quasi-split inner case the
second index type is a singleton giving the source `SA` itself with
weight one. In the other case it is empty. This proves the equality of
linear forms
$$
E.\mathrm{endoscopic} =
\sum_{j\in E.\mathrm{Index}} E.\mathrm{coefficient}(j)\,
  E.\mathrm{transfer}(j)
$$
with the given lift and without invoking ordinary stabilization.
