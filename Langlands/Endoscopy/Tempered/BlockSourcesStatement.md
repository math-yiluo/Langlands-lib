# Whittaker sources from reflected Levi factors

`Langlands.Endoscopy.Tempered.BlockSourcesStatement` separates the existence and normalization of the GL operator from the subsequent comparison of twisted traces. In AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.4 and the paragraph before Lemma 6.3.1 on p. 106, the GL operator is normalized using the Whittaker functional of a standard module. The following is an internal construction for the proper signed presentations used to study Appendix D.2, pp. 181–182.

Take a packet table, its `Transfers.Operators` and a presentation with at least one block. Assume the following inputs.

* At strictly smaller residual group in the sense of `Smaller`, the support of the residual packet is nonempty. One occurrence suffices, for instance one above the trivial character under a bijective pairing.
* The action of the lifts in Levi coordinates is the indicated signed permutation, with automorphism `θ` on the flipped factors and unchanged residual coordinate. This hypothesis uses only the group action.
* At each strictly smaller GL degree the actual factor, its automorphism and its Whittaker datum have `TemperedGLCoordinates`. In particular the factor in these coordinates is irreducible tempered, with a standard character from an invariant additive character.

Then there are `GeneralLinear.Sources` indexed by the appearing labels. Each source has an irreducible module with the prescribed subgroup and character. The sources admit a simultaneous Arthur descent. Every such descent gives the stated signed lifts, and at each appearing label the group twist is involutive and the Whittaker space has dimension one. The descended equivalence fixes this line pointwise under precomposition and is the unique twisted equivalence doing so. Repeated positions with the same label use the same equivalence.

The reason for expecting existence is that restricting `Operators.extension` for a single flip to its GL axis gives an equivalence on a tensor product with only one acting factor. Contracting the other factors gives a nonzero intertwiner on that factor. Irreducibility and Whittaker normalization allow the identity projection of the tempered model as the standard projection. This reasoning uses no prescribed normalization of the original extension. Determining its scalar on the full inducing space still requires the transfer comparison. The conclusion applies to the displayed presentations and assumes the indicated coordinates and lifts.
