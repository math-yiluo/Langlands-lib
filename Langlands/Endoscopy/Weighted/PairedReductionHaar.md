# A common change of scale for paired torus measures

Let $T,U$ be affine tori over the same nonarchimedean local field $F$.
Write $p$ for the residue characteristic. Let $e,d$ identify the character
lattices of two based data with the respective geometric character lattices
of $T,U$. For the nonstandard isogeny $\psi$ assume `GoodPrime ψ p`, so
neither lattice index on characters is divisible by $p$. Assume also
`CompatibleTori ψ e d`, which says that the rational pullback from the
second character space to the first intertwines the two actual Galois
actions. Put $P=T(F)_{0+}$ and $Q=U(F)_{0+}$ in the sense of `torusPositive`,
using convergence of $p^n$-th powers to the identity.

`PairedReductionHaarStatement` has the following conclusions.

* The rational inertia fixed dimensions are equal, as are the two prescribed
  masses `reductionMass e` and `reductionMass d`.
* There are a natural number $n$ prime to $p$ and an $F$-homomorphism
  $f:T\to U$ representing $n\psi^*$ on characters which maps $P$ bijectively
  onto $Q$ on rational points.
* For Borel measures $\mu,\nu$ on the respective groups, `PairedHaar` is
  equivalent to both being Haar measures with $\mu(P)=\nu(Q)$.
* Given the respective `ReductionHaar` measures $\mu_0,\nu_0$, these match,
  and for every matching pair there exists a common $c>0$ with
  $\mu=c\mu_0$ and $\nu=c\nu_0$.

The motivation is the local comparison of regular centralizers in
Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
Remark 17.7, with the kernel mass in Waldspurger, *Endoscopie et changement
de caractéristique*, Lemma 3.1.1(1). The representative can be sought with
an inverse up to a prime-to-$p$ power by `TorusRealizationStatement`. Such
powers are bijective on pro-$p$ subgroups. Intertwining of inertia accounts
for the equality of the mass exponents. This comparison allows an arbitrary
common rescaling over each field separately. It imposes no equality between
the maximal compact indices and makes no assertion of transfer for orbital
integrals.
