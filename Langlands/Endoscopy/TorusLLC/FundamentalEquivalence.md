# The full torus correspondence in fundamental-group coordinates

Let $T$ be a torus over a characteristic-zero field $F$ and let
$\rho\colon W\to\operatorname{Gal}(\overline F/F)$ be a continuous homomorphism.
The comparison of `TorusLLC.FundamentalComparison` can be read in both directions.
All declarations below belong to `Langlands.Endoscopy.TorusLLC`.

## Changing parameters

`cocharacterCocycleEquiv ρ T hT` is a multiplicative equivalence from
`MW.CentralParameters` to ordinary continuous cocycles with coefficients in
$\operatorname{Hom}(X_*(T),\mathbb C^\times)$. Its forward map is `cocharacterCocycle`,
given by precomposition with the equivariant map
$f\colon X_*(T)\to\pi_1(T)$ of `LocalDuality.torusToFundamental`.

For a torus the coroot lattice vanishes, and `LocalDuality.torusFundamental`
gives bijectivity of $f$. Applying `MW.cocyclePull_bijective` gives bijectivity on
cocycles and reflection of equivalence modulo coboundaries. Together with
`MW.sameParameter_pull` this proves `cocharacterCocycle_sameParameter_iff`.
For `cocharacterCocycle_bounded_iff`, take the continuous image of a compact
set containing the cocycle values under the dual of $f$ or its inverse.
On characters the latter map undoes the former because $f(f^{-1}y)=y$.

## Reading a torus law

Give $F$ a topology and let `hL : IsNaturalCorrespondence ρ L`.
For each $T$ write $A$ for the assignment of `toTorusLaw ρ L hL`, $e$ for
`cocharacterCocycleEquiv ρ T hT` and $p$ for `rationalPointsMulEquiv T`.
Then `toTorusLaw_assign_symm` gives

$$
A(e^{-1}z)(p^{-1}x)=L_T(z)(x)
$$

by cancellation in the forward formula. Three further results transfer the
clauses of `Cover.IsOrdinaryTorusLLC` to rational points.

* `toTorusLaw_surjective` realizes each character $\chi$ satisfying
  `MW.PointContinuous`. Compose $\chi$ with $p^{-1}$, which is continuous
  by `rationalPointsAffineHomeomorph`. Lift the resulting character through
  $L_T$ and then through $e$.
* `toTorusLaw_assign_eq_iff` identifies equality of assigned characters with
  `MW.SameParameter`. Equality on all rational points implies equality on all
  affine points by surjectivity of $p$. Apply the fibre clause for $L_T$ and
  reflect equivalence through $e$. The reverse implication is `MW.TorusLaw.congr`.
* `toTorusLaw_unitary_iff` characterizes bounded central cocycles by unitarity
  of $A$. Use the boundedness comparison above and test the norm on the image of $p$.

Finally, suppose `IsInducedNormalized ρ r L`. For
$T=\operatorname{Res}_{E/F}\mathbb G_m$, let $\nu$ be `identityCocharacter E`.
`toTorusLaw_induced` evaluates $A(a)$ at the rational point corresponding to
$r_E(w)$ for $w\in W_E$. The result is $a(w)(f(\nu))$. Indeed the forward
formula cancels the inverse point comparison, and the normalization of $L$
evaluates the pulled-back cocycle at $\nu$.

These are internal consequences of the coordinate comparisons and the defining
properties of a natural family. They apply equally to either reciprocity convention.
