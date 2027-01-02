# Localization of the ordinary stable-class injection in common charts

`PrenormParameters.parameterRestrictions` proves
[`ParameterRestrictionsStatement`](ParameterRestrictions.md). The square is
that of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.1.4, p. 757. The proof assumes `ClassComparison` and
uses the local evaluation rule and chart compatibilities in `CommonPlace`.
It applies to finite and infinite places without an ellipticity condition.

## The point and its global parameter

For a semisimple point $a$, `point_square` takes $s=J.\mathrm{point}^{-1}(a)$.
Since `J.point_val` preserves the underlying rational point, $a$ inherits
quasi-semisimplicity from $s$. Extend this property to $F_v$ by
[`IsQuasiSemisimple.fieldExtension`](../TwistedElliptic/OrbitalEndpointQuasiSemisimple.md).
Then [`CompactClasses.semisimple_of_quasi`](../TwistedElliptic/EllipticFinitenessProof.md)
gives a local semisimple point $b$. In `diagonal_coord`, composing the
map into the adeles with projection to $v$ gives the coefficient map to
$F_v$. For each kind of place `baseChangeCoeffEquiv_rationalExtend`
identifies the coordinates of $b$ with the diagonal coordinates of $a$.

In `exists_readout`, choose an ordinary prenorm by `prenormExistence`,
with transporter $y$, and an association by `mwAssociation`, with
transporter $z$. The chart uses conjugation by the inverse transporter,
so the composite $x=zy$ takes $s$ into the frame torus. Apply
[`ordinaryParameters`](OrdinaryParametersProof.md) at $x$ to obtain a
positive parameter $p$ with `Readout s x p`. By `J.compute` the global
label installed by `withClasses` is the class of `C.pair p.val` transported
along the given equality of source coordinates.

## Comparing normalizer lifts

`CommonPlace.restrict_readout` first eliminates this equality with the
source coordinates generalized. Write $i$ for extension of geometric
points, $\rho$ for restriction on Galois groups and $q$ for the global
translated point. Compatibility with the twist and the diagonal point
identifies $i(q)$ with the translate of $b$ by $i(x)$. Compatibility with
the Galois action and the inner cochain gives

$$
i\bigl(x u_{\rho(\sigma)}\rho(\sigma)(x)^{-1}\bigr)
 = i(x) u_{v,\sigma}\sigma(i(x))^{-1} = c_\sigma.
$$

By [`parameterChanges`](ParameterChangesProof.md), the restricted pair
$P$ has the image of the global torus coordinate and the image of each
Weyl value at $\rho(\sigma)$. The torus inclusion and conorm identities
show that $i(q)$ represents $P.\mathrm{mu}$. The extension $n$ of a global
lift carries the prescribed Weyl value of $P$ by `CommonPlace.carries`.
By `CommonPlace.connected`, $n c_\sigma^{-1}$ lies in the neutral
centralizer of $i(q)$.

`LocalEvaluation.class_of_lifts` compares $P$ with the pair $Q$ supplied
by `evaluate` at the same transporter. The torus coordinates agree by
`represents_unique` and injectivity of the local torus identification.
For a local lift $m$ of $Q$, the neutral centralizer contains

$$
(m c_\sigma^{-1})(n c_\sigma^{-1})^{-1}=m n^{-1}.
$$

By `Carries.symm` and `Carries.trans` this element induces the Weyl
value $\omega_Q(\sigma)\omega_P(\sigma)^{-1}$. Thus `LocalEvaluation.central`
puts this left correction in the subgroup at $Q.\mathrm{mu}$, as in
VII.1.1 (3), p. 750. `Pair.classOf_eq_iff` with conjugator $1$ gives the
same class for both pairs, which proves the square.

## Rational indices and omitted places

For a global rational class represented by $a$, `projects` supplies a tuple
in its localized rational orbit with the diagonal coordinates. The covering
in [`rationalSplitting`](RationalSplittingProof.md) and `orbit_same` show
that this orbit belongs to `rationalClasses O` exactly when the tuple lies
in `members O`. At each place, coordinate injectivity identifies its component
with $b$ from the square. Since `stableConjugacy` gives an equivalence
relation, membership in $O_v$ is equality of the stable orbit of $b$ with
$O_v$. Injectivity of `localChi` translates this into equality of parameters.
Using `stableClass_eq` and the pointwise squares, `product_square` obtains
precisely membership of the global label in `fibre O`. This is the comparison
of summation indices used in VII.1.12 (i), pp. 772–773. The coefficient
summation in `RationalLocalization` is separate.

At each finite place outside $V$, applying `point_square` to the supplied
`Outside` restriction and local injection gives `RationalPlaces` directly.

The cited volume is `moeglin-waldspurger-2016-twisted-stabilization-2`
(SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
