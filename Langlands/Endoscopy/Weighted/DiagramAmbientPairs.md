# Endoscopic root pairs on the reference torus

The construction uses the torus identification by conjugation in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3, pp. 148–151. The ambient orbit convention is from *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*, 2006 manuscript, §§3.3, 3.6, pp. 27–28, 33–34.

`referencePin` and `ambientPin` are geometric pinnings of the full endoscopic group on the reference torus and on the diagram torus in the connected centralizer. `referencePairs` uses every root with its corresponding coroot. The map `toReferencePair` transports the character by the inverse torus isomorphism and the cocharacter by the forward isomorphism. Since the diagram identifies the tori by conjugation, the comparison of their actual root data gives a bijection of root indices. The two lattice identities of this comparison give `ambient_image`.

`adjoint_eq_inner` compares morphisms on geometric points, using the specified adjoint action and the image of the given torus point. After base change the neutral fixed group is thus an ordinary connected centralizer. Applying `DiagramEndoscopicCut.inner_pairs` gives `actual_cut` on the diagram torus in precisely the evaluation coordinates of `Barred.evaluation`.

`AmbientPairs` requires the ambient orbit formula on the reference torus. By injectivity of the transport, its pullback gives the full ambient pair set on the diagram torus. Applying `firstPairs_iff_cut` and `actual_cut` proves `AmbientPairs.first`. With the separate signed conditions on the twisted side this constructs `RootTests`. The ambient endoscopic formula and those signed conditions remain inputs.
