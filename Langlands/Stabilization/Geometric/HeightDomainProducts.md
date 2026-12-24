# Extending product identities to one almost compact factor

This is a reduction to compact tests for the products in Arthur, *A stable
trace formula III*, pp. 39–41, (3.11)–(3.14). Work on the central height
domain of a global $K$-group with a given `GeometricTests` space $T$.
Local function evaluations are pulled back to the domain. `domainProduct`
multiplies their values at the same point. The construction does not need
injectivity of restriction from the full product to the height domain.

`HeightDomainProducts` records the local spaces, the cuspidal subspaces,
function and orbital evaluations, and a subspace $C$ at a distinguished
place $v$. There are three hypotheses.

* `HeightDomainCut` permits replacement of the distinguished factor by an
  element of $C$, agreeing on central translates of a specified compact set
  of the domain, introducing no new nonzero values there or elsewhere and
  preserving any specified finite family of local orbital values.
  `CompactOrbitalCut.heightDomain` derives this from the local condition
  along any continuous coordinate respecting central orbits.
* The product has compact support modulo the centre on the domain. A
  sufficient support criterion for Levi embeddings is
  `GlobalLeviEmbedding.compactSupportMod_of_supportedProducts`.
* When the distinguished factor belongs to $C$, the product belongs to $T$.

In the intended use $C$ is the compact modulo centre part of an almost
compact space and the other factors are ordinary tests. The `replace`
lemma uses compact representatives for the support of the product. At a
nonzero point, agreement on central translates preserves the product. At a
zero, some factor vanishes and still does after replacement. Thus the
product stays unchanged on the whole domain. Taking the empty list of
orbital arguments proves `mem` and allows `tests` to take its values in
$T$. No choice of replacement enters this multilinear map.

`CompactFactors` assumes factorization of a given family of distributions
on the compact products at the specified localizations. For each argument,
`product` uses replacement preserving its coordinate at $v$ and applies
the compact identity. This extends the identity to the given product
family. It leaves the initial compact identity as an input.
