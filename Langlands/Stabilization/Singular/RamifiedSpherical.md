# Spherical vanishing from ramification in matching coordinates

`RamifiedSphericalStatement` is a reduction of Proposition 7.5 of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), pp. 387–389. It expresses the obstruction by the inertia action on a based root datum and uses integral torus coordinates for the level argument.

## Groups and tori

Let $F$ be a nonarchimedean local field of characteristic zero, $L=\bar F$, $\Gamma=\mathrm{Gal}(L/F)$ with its Krull topology, and $E/F$ a finite Galois extension inside $L$. Give $E$ local field data extending the valuation with the module topology. Let $G$ be connected reductive with an integral model $M$ over $\mathcal O_F$ having connected reductive special fiber. Put $K=M(\mathcal O_F)$. Assume a closed split model torus $S$ maximal split in both fibers.

Take $x\in G(F)$ with connected reductive full centralizer $I$. Choose a maximal torus $T$ of $I$ as in `Choice` and `IsEllipticChoice` over $L$, split over $E$. Take a fixed dual element $\kappa$ for the Galois module of the algebraic fundamental group of $I$.

## Matching and ramification hypotheses

* Take a based datum $D$ and a `LieTorusTwist` with pinned and torus actions of $\mathrm{Gal}(E/F)$ differing pointwise by Weyl elements. Identify its original cocharacter representation equivariantly with the cocharacter lattice of $T$ over $E$. Use the induced geometric chart $\chi$ on $T(L)$ and the dual identification to express the restriction of $\kappa$ to $T$ as $s$.
* Assume the pinned action is trivial on inertia. `matchingWeyl` restricts the torus action to inertia, now valued in the Weyl group. `HasRamifiedInertia` means that for some base of the endoscopic root datum at $s$ the induced based action `lieBasedAction` is nontrivial.
* Supply a $\Gamma$-equivariant homomorphism from the pinned lattice points to $G(L)$. On characters of $X(D)$ with values in $L^\times$ trivial on the root lattice $Q(D)$, the image must be central and equal to the image through $T\to I\to G$ using the same coordinates in $\chi$. The image of the homomorphism must contain the geometric images of the rational points of the generic $S$.
* `HasIntegralPosition` requires a realization of this homomorphism in a finite integral basis of $X(D)$ by the generic points of a closed split torus in the base change of $M$ to the integral closure of $\mathcal O_F$ in $L$, with fraction field $L$.

## Conclusion

The rational classes in the geometric conjugation orbit are finite and admit representatives. There is a unique weight `IsSingularWeight` on these classes given on a transporter $g$ by `singularPairing` with $\kappa$ on $g^{-1}\sigma(g)$, using the inverse of the stabilizer inclusion onto its image. There exists an $F$-automorphism $u$ given geometrically by conjugation by a point of the pinned torus image, preserving $K$ in both directions, such that `VanishesWithTransport` holds. Thus for every bi-$K$-invariant complex function and every family of representatives the sum of the quotient integrals weighted by this character and the centralizer signs vanishes. Use the rational point topology, a common regular two-sided Haar measure, and compatible Borel quotient measures with regular two-sided centralizer Haar measures transported by $u$ followed by rational conjugation. No independent integrability assertion is made here.

The matching, elliptic torus and integral position hypotheses specify the range of this reduction. The detecting lift and its nontrivial weight are derived from the based inertia condition.
