# Full principal series as sources in rank two

`IsRankTwoPrincipalSource` means that a genuine representation is equivalent to an entire normalized principal series whose two ordinary power parameters induce an irreducible representation. The ordinary irreducibility condition is explicit. This condition singles out the case of the forward direction of `KPRankTwoPrincipalSeriesStatement` where comparison of full induced characters suffices.

For an irreducible source with a prescribed central character, `rankTwoAmbientCharacter_of_equiv` applies the equivalence to a nonzero vector and compares the two central actions. Restricting this identity to scalar powers gives the ordinary scalar character as the product of the two inducing parameters.

`exists_nonsupercuspidal_lift_of_rankTwoPrincipalSource` assumes the covered induced character formula and the metaplectic correspondence for essentially square-integrable representations. It works over a nonarchimedean local field of characteristic zero with the zero determinant twist and compatible central characters. The induced character formula gives the ordinary principal-series lift after transport by the equivalence. Evaluation on Borel coinvariants rules out supercuspidality of this lift.

If the genuine source were essentially square-integrable modulo the centre for every Haar measure on the central quotient, the metaplectic correspondence would give a discrete-series lift with the same ordinary scalar character. Each inducing parameter is trivial on the $n$th roots of unity, hence the product is as well. The elliptic witness obstruction then gives a contradiction. This proves the square-integrability implication in the forward direction by excluding its premise in this case.
