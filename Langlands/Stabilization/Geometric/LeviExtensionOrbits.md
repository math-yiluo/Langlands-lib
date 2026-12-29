# Classifying extensions by automorphisms of the Levi datum

Arthur, *On the transfer of distributions. Weighted orbital integrals*,
pp. 91–94, groups the individual extensions in (9.14) by the action of
$\operatorname{Out}_G(R')$. In *A stable trace formula I*, pp. 133–134,
the same calculation applies with the global Levi weights. This module
connects the marks of `MatrixLeviExtensions` to the finite actions in
`LeviPairOrbit`.

## Comparing the lists

For a fixed `LeviPlacement` the data in `ListData` are standard ambient
data satisfying the extension conditions. Completeness and absence of
duplicates are required for their marks, so `lookup` is a bijection onto
the individual elliptic extensions. Taking any representative of a given
mark gives the same fixed-centre index by `barredCentreOrder_move` for the
identity conjugation. In particular the entry's `iLevi` gives the weight
of its mark.

`Action` puts such a list on the whole space of a marked action. It takes
a surjection from the matrix stabilizer of the Levi mark with kernel the
embedded dual of the endoscopic Levi, and compatibility of the action
with matrix conjugation. Using `move_inner`, two lifts differing by an
inner element give the same permutation. By surjectivity and uniqueness
of marks, membership in the marked orbit is equivalent to conjugacy to
the base mark under the matrix stabilizer.

`Representatives` takes one action per pair label, with base marks meeting
every matrix orbit and no two distinct labels representing the same orbit.
These requirements concern the representatives in (9.14). They give the
bijection `classes` with the quotient by the matrix stabilizer. For any
other list of individual extensions, `classify` reads the class of its
mark and `identify` compares the two lists via `lookup`. The theorem
`orbit` proves that the marked orbit corresponds exactly to the fibre of
`classify`. Then `center` transports each entry's index to that of its
representative. `coefficient` needs the two centre orders only at the
representatives, and yields the individual extension coefficient for all
entries.

## Reading the orders at global positions

`ProperTransfers.RealizesCentre` compares a matrix datum with a transfer
representative. For a proper term an isomorphism of fixed endoscopic centres
must carry the subgroup coming from the fixed ambient centre onto its
counterpart. The index is preserved by that isomorphism. For a principal
term equality of the full embedded group with the ambient group gives
index one. Thus `GlobalWeights.center_eq` reads the index from the actual
order triple, also when `GlobalWeights` is supplied by `RealizedTransfers`.

`extensionIndices` specializes to the universes of `UnipotentPositionWeights`.
It uses the two order identities of `OrbitPositions.ofWeights` at the base
flag and product positions, respectively, together with `RealizesCentre`
at those positions. Projecting onto the centre coordinate supplies both
orders for `Representatives.coefficient`. The global kernel ratio and outer
automorphism orders are used in the separate position weights.
