# Proper geometric terms from ordinary endoscopic data

Arthur, *A stable trace formula I. General expansions*, §7, pp. 90–94,
uses auxiliary choices as in Lemma 7.1 for the summands of (7.1) and
(7.3). The transfer coefficients there use the normalization of §5,
in particular (5.3)–(5.5). `RealizedTransfersStatement` spells out a
sufficient set of transfer inputs at one finite set of places $V$.

## Indexing and choices

`ProperClass` takes all relevant elliptic classes unramified outside $V$,
excluding the principal class when $G$ is quasi-split. The predicate
checks every representative of the underlying elliptic class. This is
independent of any choices by `Setting.Datum.isPrincipal_iff_equivalent`.
In particular the principal term remains in the sum for a source that is
not quasi-split if its class occurs. `RealizedTransfers` takes finiteness
of the full set and chooses one `RealizedTransfer` per proper class.
Equivalence of two chosen data implies equality of the two indices by
injectivity of the map forgetting the unramified condition.

Each choice includes a realization, dual centre coordinates for the
rational weight, an auxiliary extension with a designated quasi-split component, the
central torus and target character of `TransferSetup`, and `TransferData`
with exceptional set contained in $V$. In particular the character law
uses both the projected source character and the auxiliary character.
Existence of these choices, including the unramified auxiliary data of
Lemma 7.1, is an input. `GoodOutside V` records the inherited conditions
on the datum, extension and levels. Equality of the weight with the class
function $\iota(G,G')$ uses independence of the representative.

The two derived dimension laws and the principal-datum criterion are
explicit inputs. `RealizedTransfer.auxiliary` uses them to produce the
induction order in `AuxiliaryTransfer`. Equality of derived dimensions
requires a source that is not quasi-split, and the designated base component
is then isomorphic to the quasi-split inner form. This step uses no
comparison of coefficients on smaller groups.

## Test spaces and rows

The linear maps `src` and `tgt` represent restriction to the specified
geometric tests. Their identification with particular restriction maps
is external. `Compatible` requires the selected strongly regular rows to
depend only on the source restriction and their joint vanishing to kill
the target restriction modulo the stable kernel. `Match` takes a finite
transfer of lifts, allowing addition of a stably null geometric test.
For the realization in `Ordinary.HeightRows`, `targetRealize` extends a
connected target test by zero off the designated tuple of local components.
`Match` then allows the whole coset modulo `stablyNull`. Its other
representatives need not have the support of this chosen lift. The inputs
here do not assert coverage of the full auxiliary test space by such lifts.

`Inputs` requires surjectivity on the source, local transfer and
determination, the unit fundamental lemma outside the exceptional set,
and `AdmissibleLift`. This last condition means each admissible test has
a lift whose projected transfer lies in the stable image of the
admissible target space. It is a separate hypothesis about admissibility.

The remaining input `ProductRows` concerns products of matching local
tests, using **one joint archimedean block**. On the target it evaluates
a stable basis element $d$. For image $\delta$ the source expression is
$\sum_\gamma \Delta_G(\delta,\gamma)I_G(\gamma,f)$, using the finitely
supported change of basis `D.transfer`. An absent image gives zero.
This is the external extended local transfer law on products in the
chosen coordinates. Allowing an arbitrary joint infinite test in a
product avoids any tensor decomposition assertion for smooth tests
within that block.

The conclusion gives transfer on all geometric tests, including the
admissible subspaces, the prescribed stable basis evaluation for every
match and uniqueness modulo the target stable kernel. It also gives the
weight and good-place assertions above. No global trace identity enters
these conclusions.
