# Regularity on fixed spaces

`BlockRegularityStatement` states the fixed-space version of the
construction and regularity proposition in Waldspurger, *La formule des
traces locale tordue*, arXiv:1205.1100v2, §2.7, p. 39. The compact
picture and the integrals are those of §1.9, p. 21. The statements on
relative presentations and comparisons between levels are derived
requirements for using that construction on the smooth space.

Fix a `RationalChambers` system \(C\) with height lattice \(\Lambda\)
and a tempered finite-length \(\omega\)-representation \(\tau\) of the
twisted Levi. Write \(P\) for `C.baseChart` and \(K\) for the common
compact open subgroup. For **every** open subgroup \(N\subset K\) the
first conclusion gives a `WeightBlock` and an open dense set \(S\) of
unitary parameters satisfying `IsWeightBlock`. In particular the source
of the block is the full right \(N\)-fixed subspace of the normalized
induction at zero, in finite-dimensional coordinates. Restriction to \(K\)
identifies this space for all twists since \(KN=K\).

## Standard operators and the weight

For a chamber \(T\) write \(Q=C(T)\). `StandardPair` uses a single
coordinate map onto the full right \(N\)-fixed subspace for \(Q\) in
both directions. The two operators \(J=J_{Q\mid P}\) and
\(J'=J_{P\mid Q}\) are the `StandardIntertwining` fractions for the
indicated charts and quotient Haar measures. The same \(S\) is contained
in the regular loci of both fractions for every chamber. Write
\(s_\ell=s+C.\mathrm{shift}(\ell)\). The block's `J` and `opp` are the
two evaluations at \(s_\ell\), even away from \(S\) with the convention
of totalized fractions. The extraneous indices outside `parabolics R a`
have zero operators.

For \(s\in S\) put \(D(s)=J'(s)J(s)\), the inverse of the \(\mu\)-factor.
The `WeightBlock.Regular` condition uses the chamber term
\[
 D(s) D(s_{\ell/2})^{-1} J(s)^{-1}J(s_\ell).
\]
It includes `RegularWeight.RegularData` at \(s\). This requires base
invertibility, smoothness near the auxiliary origin and the adjacent
chamber identities on the wall. Across a wall the forward maps differ
by a fixed left factor and the products by a fixed right factor, locally
on that wall. These are the operator identities underlying the family
in §2.7. The normalized chamber sum uses the `GMFamily` denominators and
the Euclidean measure of the relative space.

The block supplies a Laurent polynomial operator numerator and a scalar
Laurent denominator **nonzero on the entire unitary torus**. On \(S\)
their ratio agrees with the value at zero defined by `RegularWeight.weight`
through the common regular locus in the auxiliary variable. Norm
convergence from `RegularData` is the subject of `WeightedCharacterStatement`.
The existence of this presentation expresses cancellation of poles for
unitary inducing data. Indeed regularity at every unitary point gives
local fractions there. A finite cover suffices, and multiplying each
denominator by its reflected conjugate before adding gives a sum of
squares nonzero on the torus. The same combination of numerators
represents the operator. Individual intertwining factors may have poles.

## Invariance and compatibility

`Ambient` means triviality on lattice points in the relative space.
These include the twists pulled back from the ambient height by dual
projection. The open dense set is stable under these translations.
For every block satisfying the conditions, the full `J` and `opp`
families are unchanged by such twists, including their auxiliary
arguments, by the relative presentation of both fractions.

For two such blocks at any levels, the continued weights agree on the
intersection of their images for every unitary parameter. On a common
open set this is the fixed-space compatibility of the integral and its
rational continuation. Rescaling a quotient Haar measure multiplies the
corresponding standard operator by a constant which cancels in the
displayed expression. Comparing with the level given by intersection of
the two subgroups reduces to inclusions of fixed spaces. Continuity of
the pole-free fractions then gives the comparison on the whole torus.
