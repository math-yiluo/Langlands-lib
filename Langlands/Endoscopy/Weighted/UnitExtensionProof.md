# The distribution identity from twisted unit orbital integrals: the proof

`Langlands.Endoscopy.Weighted.Unramified.unitExtension` proves
[`UnitExtensionStatement`](UnitExtension.md). It is
`unitExtension_of deformationGerms`, where `unitExtension_of` derives the
statement from `DeformationGermsStatement` and `deformationGerms` of
[DeformationGermsProof](DeformationGermsProof.md) proves the latter.
Besides the definitions, the proof uses these results proved in other
modules:

* `rootBounds` (`RootBoundsStatement`) of
  [RootBoundsProof](RootBoundsProof.md), through its third conjunct
  `RestrictedCharacterStatement`;
* `pairedSeparation` (`PairedSeparationStatement`) of
  [LocalDeformationReduction](LocalDeformationReduction.md);
* `orbitValues` (`OrbitValuesStatement`) of
  [OrbitValuesProof](OrbitValuesProof.md), through both clauses of its
  fourth conjunct `GeneratorCoverageStatement`;
* `orbitalSlices` (`OrbitalSlicesStatement`) of
  [OrbitalSlicesProof](OrbitalSlicesProof.md), through its third conjunct
  `OrbitAtClassStatement`;
* `auxiliaryRows` (`AuxiliaryRowsStatement`) of
  [AuxiliaryRowsProof](AuxiliaryRowsProof.md), through both conjuncts
  `AuxiliaryTransportStatement` and `AuxiliaryShiftStatement`;
* `auxiliaryGerms` (`AuxiliaryGermsStatement`) of
  [AuxiliaryGermsProof](AuxiliaryGermsProof.md), through its third
  conjunct `ClassGermStatement`;
* `inducedExtension` (`InducedExtensionStatement`) of
  [InducedExtensionProof](InducedExtensionProof.md), through its second
  conjunct `InducedIdentityStatement`;
* the lemma `InducedClasses.mem_stable_iff` of
  [InducedExtensionProof](InducedExtensionProof.md): a stable
  distribution lies in the sum of the stable local duals if and only if
  it has finite orbital support.

The finiteness instances of the two index types of `UnitShifts` are made
local instances, so that the restricted characters and the two character
sets are read with the same instances as in the structure.

## Two lemmas

* `LeviSlices.UnitData.atClass`: for an orbital presentation with unitary
  character over a Hausdorff, locally compact, totally disconnected space
  of classes, `UnitData` at a class $c$ implies `AtClass` at $c$. The
  data `UnitData` and `OrbitData` have the same first conditions
  (separation, local compactness and closedness of the Levi, the two
  countability conditions, local properness of the incidence) and the same
  transverse determinant $\Delta$, continuous and nonzero at $c$. Near
  $c$ both require the relative factor to be the square root of the
  normalized absolute value of $\Delta$. Where `UnitData` asks for
  `PointFormulas` at a nearby class $y$, `OrbitData` asks that the local
  dual at $y$ lie in the span of the distributions with matching orbital
  formulas `Orbital`. The second clause of `GeneratorCoverageStatement`
  derives the latter from the former, for a unitary character. Then
  `OrbitAtClassStatement` turns `OrbitData` at $c$ into `AtClass` at $c$.
* `UnitDescent.realizes`: assume `DeformationGermsStatement`, a field of
  characteristic zero, a finite set $S$ of characters separating
  constants and a unit descent of an ordinary form $R$ for a presentation
  $O$ and translations $a$ (a `UnitDescent`). Then some weighted descent
  $W$ over $S$ realizes $R$ under the translations $x\mapsto a(x)$ with
  the coordinate radius, and contains every distribution of finite
  orbital support for $O$. Take the weighted descent $W$ and the flat
  data of the unit descent. `DeformationGermsStatement`, applied to them,
  the separation and the hypothesis `UnitOrbits`, gives in its third
  conclusion that $W$ realizes its top form under the translations; the
  top form is $R$ by hypothesis. The first clause of
  `GeneratorCoverageStatement`, applied to the unitary character and the
  hypothesis `HasValues` at every class, gives the containment.

## The theorem

`unitExtension_of` fixes $F$ of characteristic zero with residue
characteristic $p>5$, a family $p$ indexed by $\iota$ with the regular
identity on the ambient-regular rows, a member $p_i$ with class data $H$
(an `InducedClasses`), unit shifts $U$ (a `UnitShifts`) and a stable
distribution $\delta$ of finite orbital support. The index type of the
stable tests carries the topology `H.topIndex`.

* **Separation.** `RestrictedCharacterStatement` for the exponential
  bound of $p_i$, the bound $p>5$, the restricted characters of $U$ and
  the bound on their number gives `SmallRootCoordinates` for $S$ and
  `TwistRoots` for $(S,S',D)$. `PairedSeparationStatement` then gives
  that both $S$ and $S'$ separate constants.
* **The ordinary descent.** The character of `H.ordinary` is unitary by
  the first clause of `U.descent`. `UnitDescent.realizes` for
  `U.descent` and the separation on $S$ gives a weighted descent $W$
  realizing `(p i).R` under the translations `U.a`, and containing every
  ordinary distribution of finite orbital support.
* **The auxiliary shifts.** Let $\delta'$ be a stable distribution of
  finite orbital support and $n$ an auxiliary index. The hypothesis
  `U.motion n` gives lifted translations $a'$ of the auxiliary ordinary
  space, locally matching `U.b` on the regular rows of the matching of
  `U.rows n` and locally commuting with each central translation, and a
  unit descent for $a'$. `UnitDescent.realizes` with the separation on
  $S'$ gives a weighted descent $W'$ realizing the auxiliary ordinary form
  and containing the auxiliary distributions of finite orbital support.
  These data form an `AuxiliaryMotion` for `U.rows n`, $S'$ and `U.b`.
  `AuxiliaryShiftStatement` applies to it with the continuity of the
  stable class map, the density of the ambient-regular rows, the
  continuity of the evaluations (fields of $H$), the continuity of the
  class action `U.σ`, the law `U.classes` and its limit `U.at_one`, and
  to $\delta'$, which lies in the sum of the stable local duals by
  `mem_stable_iff`. Its second conclusion is the `ShiftData` of the
  auxiliary space for $S'$, the coordinate radius, the translations
  `U.b` and $\delta'$.
* **The equisingular slices.** Let $c$ be a stable class with
  `Equisingular H.M (H.y c)`. The first clause of `U.slices c` gives Levi
  slices $D_0$ of `(p i).R` for `H.ordinary` with Levi `(p i).M` and unit
  data at `H.d c`; by `UnitData.atClass` with the unitary character of
  `H.ordinary` they satisfy `AtClass (H.d c)`. For an auxiliary index
  $n$, the second clause gives Levi slices $D_n$ of the auxiliary ordinary
  form for the presentation of `U.rows n`, with unit data at every
  central translate of the image of $c$. The character of that
  presentation is unitary by the first clause of the unit descent in
  `U.motion n`. `AuxiliaryTransportStatement` for `U.rows n`, with the
  continuity of the class map, the density and the continuity of the
  evaluations, gives for every central point $x$ the local lift
  `LocalLift` at $c$ with the class map $x$-translate of the class map
  of `U.rows n`. The `AuxiliarySlices` at $c$ consist of the height,
  space of classes, class map and presentation of `U.rows n`, the
  translated class maps, these local lifts, the slices $D_n$, and at each
  central point the slice condition `AtClass` obtained from the unit
  data by `UnitData.atClass`. This is `H.Slices`.
* **Conclusion.** `ClassGermStatement` turns `H.Slices` into `H.Germs`.
  The `InducedShifts` of $H$ consist of the fields of $U$ (central
  parameters, restricted characters, translations, class action and
  geometric action) together with $W$, its realization of `(p i).R`, its
  containment of the ordinary distributions of finite orbital support and
  the auxiliary shift data. `InducedIdentityStatement` for the family
  $p$, the member $i$, $H$, `H.Germs`, these shifts and $\delta$ gives
  finite orbital support of ${}^tT\delta$ and
  $$
   r^{\mathcal E}(\delta)=r({}^tT\delta).
  $$

## Relation to the source

The statement and its sources are described in
[`UnitExtension`](UnitExtension.md): C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016),
II.4.4–8, pp. 303–309
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
This file proves the implication stated there for the data as given. The
proof uses no property of the class data or unit shifts beyond the
fields of `InducedClasses` and `UnitShifts`. The unit deformations of
II.1.5 and II.1.7 enter through `DeformationGermsStatement`, the
generation by orbital integrals through `GeneratorCoverageStatement`,
the local expansion of II.2.1–3 and II.4.5 through `ClassGermStatement`,
and the passage from the regular sums to the geometric orbital dual
through `InducedIdentityStatement`.
