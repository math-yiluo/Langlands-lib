# Comparing the torus and reductive lattice quotients

Consider a commutative square from a torus quotient $S\to\bar S$ to a
reductive quotient $G\to\bar G$. Write $A$ and $B$ for the induced
comparisons $X_*(S)\to\pi_1(G)$ and $X_*(\bar S)\to\pi_1(\bar G)$.
Suppose $A$ is surjective and $B$ is bijective.
`ReductiveLattice.fromTorusEquiv` identifies the two descriptions of
$\bar Y_{+,\mathrm{tor}}$ via the map in [ReductiveLatticeMap](../ReductiveLatticeMap.md).
On a representative $x$, `fromTorusEquiv_val` gives the class of $B(x)$.

This is a consequence of the lattice constructions in T. Kaletha, *Rigid
inner forms of real and p-adic groups*, Ann. of Math. **184** (2016),
§4.1, pp. 578–580. The special case where the reductive object is the same
torus object and both maps are identities identifies the torus term of the
square in Theorem 4.11. Indeed, `torusFundamentalMap_id` uses the identity
law of the fundamental group functor and the comparison of a presentation
with itself. It reduces both maps to `torusToFundamental`, which is bijective
by `LocalDuality.torusFundamental`.

## Proof

1. By equivariance and commutativity of the square, $B$ carries the torus
   augmentation subgroup into the reductive one. Surjectivity of $A$ lifts
   every generator of the latter, giving equality in `augmentation_map_eq`.
   Injectivity of $B$ now gives injectivity on the full quotients by the
   kernel formula for `Submodule.mapQ`, hence on their submodules.
2. Take a generator on the reductive side with representative $m$ killed
   by the norm of a splitting level. Lift it to $x$ through $B$. Equivariance
   and injectivity imply that the same level acts trivially on $X_*(\bar S)$
   and its norm kills $x$. By Fact 4.1 (`ybarPlusTorNorm`), the class of $x$
   is torsion. The image therefore contains the span of all generators.
