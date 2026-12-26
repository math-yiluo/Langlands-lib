# The same inducing data for ordered transfer and the Whittaker calculation

`OrderedSignedSourceStatement` is an internal application of the GL normalization and ordered Levi constructions. Its motivation is AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.4 pp. 18–19, §1.10 pp. 29–30, Lemma 6.3.1 pp. 106–107 and Appendix D.2 pp. 181–182. The identity on p. 30 concerns a specific extension. A calculation of its action on a Whittaker functional must use the same normalized GL operators and residual component representative as the transfer calculation.

Fix a `TablePlace` with a proper signed presentation, a common field, reflections `I` and Levi factors `F`. The ambient key is presented and tempered and the residual key is presented. The lower hypotheses concern tempered keys of the same residual index strictly smaller than the ambient one. They give pairing, ECR2 and multiplicity freeness. On even orthogonal keys other than the split zero group they also give bijectivity of the pairing and the actual determinant action.

Use the residual datum $(N_0,\xi)$ with the following alternatives.

* For split $O(0)$ assume `TrivialEndpoint` and a residual occurrence.
* Elsewhere assume `ResidualSelection` for this datum inside the identity component. In the even orthogonal case with the residual word component outside the plus subgroup, require `DetectsOuterGeneric` at its ordered shift.

The other inputs are the ordered image and lifting principles, the signed group lift equations, the matrix and Whittaker coordinates of each GL factor at strictly smaller degree, the unpaired Arthur realizations over the specified field and character, and ordered residual cuts with their geometry. For every GL twist family with the prescribed group action fixing the specified Whittaker lines pointwise, assume `OrderedLevi.Orbital` for each Weyl element and residual component. In particular the full paired trace normalization in that orbital formula is an input.

The conclusion supplies an `OrderedSwap.Parabolic` with the given group twists, factors and cuts. It gives residual `ProductECR` at all components and a `TablePlace.SignedSource` for the chosen word. The source uses the ordered shift, the given Levi factors and residual datum, and the product of the specified GL Whittaker data. Its twist family descends from the parabolic's sources. The same family yields `LeviProduct.Matching` for all pairs of a Weyl element and a residual component.

The construction uses reflection restriction to obtain the sources, the determinant action to recover connected fibers, and ordered matching to produce the witnesses used in the signed calculation. These are conditional conclusions for the signed presentations in `PacketTable`. The statement does not construct the assumed orbital formulas or prove the Jacquet equations for the induced operator.
