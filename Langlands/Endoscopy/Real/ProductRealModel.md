# Identification of standard real sums at fixed weights

`ProductGlobalization.WeightModel s k x` isolates the realization by Weil
matrices from `Discrete D x k` in [ProductGlobalization](ProductGlobalization.md).
The motivation is the comparison of auxiliary standard parameters in
AGIKMS, arXiv:2410.13504v3, Appendix E.3, pp. 197–199. The argument here
is internal to the explicit line and plane models used there for the
constituents of Arthur §6.1, pp. 303–304.

For a fixed shape $s$ and marked list $k$, a weight model is a list of
classes with those models in the marked order whose formal sum is $x$.
`Model.unique` first compares representatives in the specified bases.
A homomorphism out of $W_{\mathbb R}$ is determined by its values on
$\mathbb C^\times$ and $j$, since the other component consists of $zj$.
The line models agree on $\mathbb C^\times$ and have the same sole entry
at $j$. In each plane model the diagonal matrices and the full matrix at
$j$ agree. The representatives are therefore equal as homomorphisms,
which implies equality in the conjugacy quotient.

`WeightModel.unique` uses this for every row, obtains equality of the two
lists and applies `assemble`. Thus `Discrete.unique` even allows different
`RealData` for the two sums. The implication `identification D` proves
`IdentificationStatement D` without using the central character equality.
The conclusion concerns the standard general linear sum. It does not
recover the orientation of a lift to a special orthogonal group.

For any supplied globalization `g`, `AtWeights.weightModel` commutes the
component map through the multiset defining `g.sum`. Hence componentwise
realization gives equality with any discrete sum for the indicated list
(`AtWeights.eq_of_discrete`). In particular `AtWeights.distinguished` gives
`g.atReal v = P.phi` for the initial list. These results require no global
existence theorem and construct no global representation.
