# Constituent-pair multiplicities under cyclic weak base change

`cyclicWeakBaseChangePairMultiplicityUniverseZero` proves
`CyclicWeakBaseChangePairMultiplicityUniverseZeroStatement`. It uses
the partial cuspidal-pair continuations from
`cuspidalPairBoundaryNonvanishingUniverseZero` over the base field `F` and the
extension `E`. Both fields are in `Type`, with independent universes
for their spectral presentations.
[Boundary nonvanishing and partial continuation](../../Global/Factors/CuspidalPairBoundaryNonvanishingUniverseZeroProof.md)

## Constituents and spectra

The supplied attachments enumerate the constituent occurrences of the four
isobaric data by finite types. For each occurrence, the proof uses the actual
cuspidal realization and its attached spectral presentation.
`CuspidalOperatorRealization.hasUnitaryCentralCharacter_of_isUnitarizable`
gives unitary central characters for these realizations.
`cuspidalUnitaryContragredientExistence` and
`cuspidalDualPresentationExistence` give actual duals and presentations
for the second family over each field. Their finite-place eigenvalues are
the inverses of those of the original constituents. Over `F`, the proof
applies the finite-order determinant twist to each constituent and
presentation of the first family for every character power `ηᵏ`,
`0 ≤ k < [E : F]`. These powers are trivial on the norm image, hence have
finite order. The determinant twists preserve unitarizability and therefore
have unitary central characters.

The attachments identify the Euler polynomials of the aggregate spectra
with those in the weak transfer hypotheses at almost all places.
The degree records the rank and the Euler polynomial determines the
eigenvalue multiset. The proof thus obtains the residue-degree power
identity for the aggregate multisets of both weak lifts at every place over
a cofinite set of base places. One finite set `S` of places of `F` can be
omitted to ensure these identities, the unramified norm-character order
formula and the availability of the twisted and dual presentations.
Over `E`, the omitted set consists of all places over `S`.

## Local factors and global products

At a retained base place `v`, let `ζ` be the value of `η` on a uniformizer
and let `f` be its order. `cyclicNormKernelUnramifiedOrder` identifies `f`
with the residue degree of every place `w` over `v` and gives ramification
index one. The degree formula gives `d/f` such places, where `d = [E : F]`,
and `WeakInductionPairLog.residueCard_above` gives `q_w = q_v^f`.
For each pair of eigenvalues `α` and `β` from the two original aggregate
spectra, `cyclicCuspidalLocalProduct` gives the denominator identity

\[
\prod_{k=0}^{d-1}(1-\zeta^k\alpha\beta^{-1}q_v^{-s})
 = (1-\alpha^f\beta^{-f}q_v^{-fs})^{d/f}.
\]

The finite products over constituent occurrences expand to the products
over the aggregate multisets. Inverting the denominators gives the local
Euler-product identity between the product over twists and the product over
places `w` above `v`.

`cuspidalPairAbsoluteConvergence` gives the unordered Euler products for
each pair on `Re(s) > 1`. The proof commutes these products with the finite
pair products, reindexes the retained places of `E` as a dependent sum
over the retained places of `F` and groups the resulting product into its
finite fibres. The local identities give equality throughout `Re(s) > 1`.
On a common farther-right half-plane, both products equal their finite
products of meromorphic continuations. The meromorphic identity theorem
then identifies the germs at `s = 1`, where the order of each finite
product is the sum of its individual orders.

## Counting the orders at one

`cuspidalPartialPairOrderOne` gives order `−1` when the two realizations in
a pair are contragredient and order `0` otherwise. By symmetry and
uniqueness of contragredients, pairing with the chosen dual of the second
constituent tests equality of the original cuspidal classes, including
their ranks. The negative of each order sum is therefore the number of
matching pairs of occurrences. Rewriting the finite enumerations as the
original multisets gives `IsobaricData.equalConstituentPairCount`, with the
sum over character powers on the base-field side.
[Partial pair orders at one](../../Global/Factors/CuspidalPartialPairOrderOneProof.md)

## Sources

Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula*, Annals of Mathematics Studies 120 (1989), Chapter
III, (1.1) and Definition 1.1 on printed p. 199 give the weak transfer rule.
Equations (2.1)–(2.3) on p. 200 give absolute convergence and the boundary
behavior of the pair functions. The proof of Theorem 3.1 on p. 201 uses
the exact local character order and the degree quotient. Lemma 4.3 on
p. 204 gives the grouped pair product, and the proof of Theorem 4.2 on
pp. 205–206 and 209–210 uses the additive pole orders of constituent
products. Printed pp. 199–210 correspond to pp. 213–224 of the PDF.
