# Power-saving errors and rigidity in one lattice class

`RigidityStatement` collects the analytic assertions (1)–(3) of Mœglin
and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.1, printed pp. 276–278. The distance comes from II.1.2, p. 187
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

Work on a split torus $A(F)=(F^\times)^I$ over a non-archimedean local
field of characteristic zero, with $S$ the finite set of relative roots in
integral coordinates. All absolute values on $F$ use $|\varpi|_F=q^{-1}$.
For a nonnegative radius $d$ tending to zero at one, `LogGerm.Equivalent S d`
means that for some $r>0$ and every $c>0$ the difference is bounded by
$C d(a)^r$ sufficiently near one on

$$
 \{a:\ |\alpha(a)-1|_F>c d(a)\text{ for every }\alpha\in S\}.
$$

Both $C>0$ and the neighborhood may depend on $c$. For uniqueness and
separation the radius must be bounded near one by a positive multiple of
$R(a)=\sum_i|a_i-1|_F$, as in `LogGerm.RadialUniquenessStatement`. This
includes $R$ itself. Application to the distance $d(\exp H)=|H|$ requires
the indicated local comparison for the chosen exponential chart and norm.
The statements allow arbitrary finite families of nonzero characters,
without needing a reduced root system.

* `ProductSavingStatement` asserts that multiplication by any finite
  product of the root logarithms preserves equivalence to zero. Repeated
  factors are allowed. This implication is valid even for a set containing
  the trivial character.
* `GermUniquenessStatement` asserts that a function whose germ belongs to
  the image of `logSpan F S` and which is equivalent to zero has zero germ.
  This span includes the empty product and all products indexed by
  independent families of any length in $S$, hence all the $U_J$ for
  intermediate Levi spaces. The conclusion is equality locally almost
  everywhere for Borel Haar measure. The estimate is imposed on the given
  representative, which can differ on a null set from the logarithmic
  combination.
* `ClassSeparationStatement` uses a single $J\in\mathcal J(S,n)$ for
  $n>0$. If the germ of $f$ belongs to $U_J$ and $f$ is equivalent to
  the constant $c$, then both the germ and $c$ vanish. The common lattice
  allows a simultaneous zero of the restricted logarithmic products by
  extrapolation in one scalar parameter. No lower bound on the residue
  characteristic occurs. This assertion concerns a single class and gives
  no separation assertion for the sum of the positive-degree spaces.
