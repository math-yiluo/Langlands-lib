# Local torus classes over one splitting field

`FiniteTorusDuality` concerns a torus $T$ over a nonarchimedean local field
$F$, a separable closure $K$ and a finite Galois splitting field $E$ inside
$K$. It allows ramification and positive characteristic. It asserts finiteness
of the locally constant first cohomology of $T(K)$ and the existence of an
isomorphism
$$
d\colon H^1(F,T)\longrightarrow (X_*(T_K)_{\operatorname{Gal}(K/F)})_{\rm tors}.
$$
For each fixed dual point $\kappa$ and each class $y$, the value of the
character induced by $\kappa$ on $d(y)$ must be realized by the exponential
cup computation over this particular $E$. This is the matching condition in
`HasTorusValueOver`. It gives a way to recognize the class map without
choosing a basis of the geometric lattice. Independence of the splitting
field is a separate issue.

`FiniteTorusDualityStatement` states a reduction of this assertion to seven
explicit premises. The reduction comes from the local torus duality used in
Ngô §1.6.1 and the finite tensor theorem of Serre, *Local Fields*, Chapter IX,
§8, Theorem 14.

* `FiniteInvariantStatement` and `LocalTateClassStatement` supply a relative
  class of invariant $1/[E:F]$ satisfying the subgroup hypotheses.
* `FreeTensorCupStatement`, `NormZeroCocycleStatement` and
  `FiniteTensorStatement` provide the finite tensor calculation and its
  representative with prescribed sign.
* `ExponentialCupStatement` evaluates the character on that representative.
* `TorusSplittingStatement` compares the tensor model to the cohomology
  of actual points.

The cocharacters in the tensor model are defined over $E$. Their comparison
to those over $K$ uses `cocharacterLattice.towerExtension_bijective` and
`cocharacterLattice.towerExtension_galois` together with the surjectivity
of restriction of automorphisms. Thus the target in the conclusion uses
the full Galois action on geometric cocharacters.
