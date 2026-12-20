# The induced family: transport data and the identity of finite orbital support

`Langlands.Endoscopy.Weighted.Unramified.inducedExtension` proves
[`InducedExtensionStatement`](InducedExtension.md), the conjunction of
`InducedTransportStatement` (theorem `inducedTransport`) and
`InducedIdentityStatement` (theorem `inducedIdentity`). Besides the
definitions it uses results proved in other modules:

* `inducedRegular` (`InducedRegularStatement`) of
  [InducedRegularProof](InducedRegularProof.md), through its third
  conjunct `InducedComparisonStatement`: every member of a family of
  `InducedRegular` data has the intermediate comparisons
  `InducedRegular.Comparison`, and the regular identity on the
  ambient-regular rows is equivalent to `RegularData.OnRegular` for the
  family `toRegular`;
* `rootBounds` (`RootBoundsStatement`) of
  [RootBoundsProof](RootBoundsProof.md), through its third conjunct
  `RestrictedCharacterStatement`;
* `orbitalSupport` (`OrbitalSupportStatement`) of
  [OrbitalSupportProof](OrbitalSupportProof.md), through
  `FiberDimensionStatement` and `FiniteOrbitSupportStatement`;
* `semisimpleExtension` (`SemisimpleExtensionStatement`) of
  [SemisimpleExtensionProof](SemisimpleExtensionProof.md), through both
  conjuncts `ClassTransportStatement` and `SemisimpleIdentityStatement`;
* the theorems `UnramifiedCoefficient.matchedInvariants` and
  `UnramifiedCoefficient.translatedRows` of
  [ShiftTransport](ShiftTransport.md), `CentralTorusShifts.shiftWeights`
  and `CentralTorusShifts.shiftRepresentatives` of
  [CentralTorusShifts](CentralTorusShifts.md), and
  `ClassData.germSupports` and `GermSupports.map_le` of
  [SemisimpleExtensionProof](SemisimpleExtensionProof.md) and
  [GeometricExtensionProof](GeometricExtensionProof.md).

Fix an induced datum $P$ with class data $H$ (an `InducedClasses`) and
shifts $U$ (an `InducedShifts`). Write $\ell$ for the full Levi matching
`P.L.allRows` and $m$ for its restriction `P.L.rows` to the
ambient-regular indices, $T$ for the test transfer `P.L.T`, $p$, $q$ and
$d:C\to Y$ for the class maps of $H$. Throughout, the full matching
$\ell$ carries the matched invariants and the translation of rows, while
the scalar identity is assumed on $m$ only.

## Lemmas on the class data

* `InducedClasses.matchedInvariants`: $\ell$ has matched invariants for
  $p$, $q$, $d$. By the field `value` of the Levi matching, the
  coefficient of $\ell$ at a regular row $j$ and an index $i$ is the
  unramified coefficient at $(q_j,p_i)$; it is nonzero exactly when a
  diagram exists (`UnramifiedCoefficient.value_ne_zero_iff`), and the
  field `diagrams` of $H$ then gives $p(i)=d(q(j))$. This is
  `UnramifiedCoefficient.matchedInvariants`.
* `InducedClasses.geometric_le`: the sum of the ordinary local duals over
  the classes $d(c)$, $c\in C$, lies in the sum over all classes of $Y$,
  since each summand is one of the latter.
* `InducedClasses.onFiniteOrbits_of_mem`: an ordinary distribution in the
  first of these sums has finite orbital support. By `geometric_le` it is
  in the sum over all of $Y$, which is the space of distributions of
  finite orbital support for the presentation `H.ordinary` by
  `FiniteOrbitSupportStatement`.
* `InducedClasses.mem_stable_iff`: `FiniteOrbitSupportStatement` for the
  presentation `H.stable`: a stable distribution lies in the sum of the
  local duals over $C$ if and only if it has finite orbital support.
* `InducedClasses.localExpansions`: for a comparison $h$ and the matched
  invariants, the hypothesis `H.Germs` gives
  `ClassData.LocalExpansions` for `H.toClassData h m`.
  `FiberDimensionStatement` for `H.ordinary` at $d(c)$ and for `H.stable`
  at $c$ gives finite dimensionality of both local test quotients at every
  class; the local comparisons with expansion and vanishing on the
  equisingular classes are `H.Germs`. The tower of the regular data is
  `distributionTower P.tower P.aux` and its regular locus is the ambient
  one, so the two formulations agree by definition.

## Lemmas on the shifts

* `InducedShifts.translatedRows`: near one, $\ell$ is translated by
  $U.a(x)$ and $U.b(D(x))$ with trivial multiplier. This is
  `UnramifiedCoefficient.translatedRows` for the continuous central
  homomorphisms $z$, $z'$ with the invariance of diagrams, the
  representative law on the source (`U.source`, with factor $\omega(g)$)
  and on the target (`U.target`, with factor one). Near one, $z(x)$ and
  $z'(x)$ lie in the open subgroups on which the two unramified
  characters are trivial, so the coefficient is unchanged.
* `InducedShifts.roots`: `SmallRootCoordinates` and `TwistRoots` for
  $(S,S',D)$. These are the first two conclusions of
  `RestrictedCharacterStatement` applied to the exponential bound
  `P.bound`, the hypothesis that the residue characteristic exceeds five,
  the restricted characters `U.restricted` and the bound `U.card` on the
  number of absolute roots.
* `InducedShifts.toClassShifts`: the `ClassShifts` of
  `H.toClassData h m`. The tori, roots, translations, class action and
  descent data are those of $U$, the character is the trivial
  homomorphism (locally constant as a constant map), the row law is
  `translatedRows`, and the weight and representative laws are
  `CentralTorusShifts.shiftWeights` and
  `CentralTorusShifts.shiftRepresentatives` of the geometric action
  `U.geometricAction`. The covering field follows from
  `onFiniteOrbits_of_mem` and `U.covers`, and the auxiliary field from
  `mem_stable_iff` and `U.auxiliary`.

## Transport

`inducedTransport` fixes $F$ of characteristic zero with residue
characteristic greater than five, $P$, $H$ and $U$.
`InducedComparisonStatement` for the one-member family consisting of $P$
gives a comparison $h$ for $P$. Since `InducedRegular.Comparison` is a
proposition, the regular data `P.toRegular h` do not depend on the
choice of $h$. The first four conclusions are `matchedInvariants`, the
two parts of `roots` and `translatedRows`. The last is the second
component of `ClassTransportStatement` for `P.toRegular h`, the class
data `H.toClassData h m` and the shifts `U.toClassShifts`: its transfer
is $T$, its stable filters are the class filters of $q$ and its
equisingular condition is `Equisingular H.M (H.y c)`, as in the target.
The index universe of the family is taken to be the lowest one; it does
not occur in the conclusion.

## Identity and support

`inducedIdentity` fixes a family $p$ indexed by $\iota$ with the regular
identity on the ambient-regular rows, a member $p_i$ with class data
$H$ satisfying `H.Germs`, shifts $U$ and a stable distribution $\delta$
of finite orbital support. `InducedComparisonStatement` for $p$ gives
comparisons $h$ and the equivalence of the regular identity with
`RegularData.OnRegular` for the family $i\mapsto$ `(p i).toRegular (h i)`,
so that family satisfies `OnRegular`. By `mem_stable_iff`, $\delta$ lies
in the sum of the stable local duals over $C$.

* **Finite orbital support of ${}^tT\delta$.** The first component of
  `ClassTransportStatement` gives row control and detection for the
  ambient-regular rows at every class. With `localExpansions`, these
  build `ClassData.germSupports`, whose source and stable filters are the
  ordinary class filters at $d(c)$ and the stable class filters at $c$.
  `GermSupports.map_le` says that the transpose of $T$ maps the stable sum
  into the ordinary sum over the classes $d(c)$. Hence ${}^tT\delta$ lies
  there, and `onFiniteOrbits_of_mem` gives finite orbital support of
  ${}^tT\delta$ for `H.ordinary`.
* **The identity.** `SemisimpleIdentityStatement` for the family
  `toRegular`, the member $i$, the class data `H.toClassData (h i) m`, the
  local expansions, the shifts `U.toClassShifts` and $\delta$ gives
  $$
   r^{\mathcal E}(\delta)=r({}^tT\delta).
  $$
  The tower of `toRegular` is `distributionTower (p i).tower (p i).aux`
  with the same elliptic lifts and coefficients, its ordinary datum is
  `(p i).R` and its transfer is `(p i).L.T`, so this is the identity of
  `InducedIdentityStatement`.

## Relation to the source

The statement and its sources are described in
[`InducedExtension`](InducedExtension.md): C. Mœglin and J.-L.
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), II.4.4–8, pp. 303–309
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
This file proves the implication stated there for the data as given. The
proof uses no property of the class data or shifts beyond the fields of
`InducedClasses` and `InducedShifts` and the hypothesis `H.Germs`. The
passage from the regular sums to the geometric orbital dual, the
expansions under central shifts and the comparison of constant terms
(II.4.5–8) enter through `SemisimpleExtensionStatement`.
