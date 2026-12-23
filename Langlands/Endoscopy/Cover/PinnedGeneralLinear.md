# Split general linear groups in the pinned matrix model

For a field \(F\), take the diagonal torus in \(\mathrm{GL}_{r,F}\) and the
splitting extension \(F/F\). The complex dual group is
\(\mathrm{GL}_{r,\mathbb C}\) in its defining representation. The module
constructs `PinnedGeneralLinear.dualGroup` and proves `isPinnedWeilSection`
for the section \(w\mapsto(1,w)\) of the product matrix L-group. These two
constructions work for every \(r\). The statement `RankOneStatement`
specializes the full matrix realization to \(r=2\).

## Duality and torus points

In diagonal coordinates the root and coroot for the ordered pair \(i\ne j\)
are the differences of the corresponding coordinate characters and
cocharacters. See J. S. Milne, *Algebraic Groups* (2017), Examples 21.6,
21.15 and 21.16, pp. 426 and 430–431. The equivalence `duality` takes
complex characters to cocharacters over \(F\) with the same coordinates.
The transpose identity follows by commuting the factors in the dot product,
and `coord_root` checks the ordered differences. The changes of universe in
the index sets preserve both indices in their given order.

Given a base \(B\) on the complex side, `pinning` uses the transported
base of the flipped pairing on the \(F\)-side. Both pinnings are obtained
from `GeneralLinear.DiagonalPinning.splitPinning`. Even for \(F/F\) the
lattices in `SplitPairing` belong to the pulled-back torus. Hence `datum`
composes `duality` with the flip of `SplitPinning.baseChangeRootDatumEquiv`.
The support is unchanged by this base change. This gives `mem_base_iff`,
and the pulled-back pinning supplies `isSplitPairingOf` for the diagonal
inclusion.

For any split complex torus \(S\) and lattice map \(e:X^*(S)\to Y\),
`PinnedDualGroup.pointOfWeight` sends a homomorphism \(t:Y\to\mathbb C^\times\)
to the point corresponding to \(t\circ e\) under
`characterLattice.pointCharactersEquiv`. The evaluation proof cancels the
two maps identifying the global functions on \(\operatorname{Spec}\mathbb C\)
with \(\mathbb C\). In `dualGroup` the map \(e\) is the weight map of
`datum`. The defining representation is the identity closed immersion,
and `standard_surjective` compares the matrix entries of its rational
points with `GeneralLinear.rationalPointsEquiv`. Thus its image is the
whole dual fibre. Connectedness uses the connected complex general linear
group.

The group \(W\) can be any group with a topology. For every continuous
homomorphism \(q:W\to\operatorname{Aut}_F(F)\), the algebra map identity
forces \(q(w)=1\). The identity pinned isomorphism and Weyl element \(1\)
therefore verify the compatibility of the constant matrix section. This
is the split case of the Weyl correction in R. P. Langlands and
D. Shelstad, *On the Definition of Transfer Factors*, §§2.1 and 2.6,
and T. Kaletha, *On L-embeddings and double covers of tori over local
fields*, §4.1, equation (4.1.1). The Tits convention comes from the
pinning, so the construction needs no choice of matrix entries for an
independently normalized root vector.

## The rank-one statement

For \(\mathrm{GL}_2\), `rankOneBase` uses the base with adjacent indices.
Its support is nonempty, and the adjacency equation forces the unique
ordered pair \((0,1)\), denoted `positive`. The transported support is
the same singleton by `rankOne_support`. Injectivity of the simple root
parametrization gives `rankOne_root_ne_one`, namely \(x_{01}(1)\ne 1\).

`PinnedDualGroup.simpleTits_ne_one` applies to any pinned dual group.
If a representative were the identity, injectivity of the torus embedding
would force the corresponding reflection to fix every dual point. For a
root \(\alpha\), take \(t(y)=2^{\langle\alpha,y\rangle}\). At the coroot
\(\alpha^\vee\) this gives \(4\), whereas precomposition with the
coreflection gives \(1/4\). This proves nonidentity whenever a simple
Tits representative exists.

`RankOneStatement` asks for `IsPinnedRealization` with this section, the
singleton support, the nonidentity root matrix and a unique nonidentity
simple Tits representative. `rankOne_of_inputs` deduces it from the seven
general propositions in `PinnedDualGroup`. It uses `CentralizerStatement`,
`RootsStatement`, `SimpleTitsExistsStatement`, `SimpleTitsUniqueStatement`,
`BraidStatement`, `ContinuityStatement` and `WeilSectionStatement` via
`PinnedDualGroup.isPinnedRealization`. The simple-lift component then gives
existence and uniqueness at `positive`, and the reflection argument gives
nonidentity. The deduction is conditional on those propositions.
