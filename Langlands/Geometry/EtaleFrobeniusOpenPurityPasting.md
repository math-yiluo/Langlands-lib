# Purity base change through an open restriction

The restriction of a cohomological correspondence uses the exceptional base-change map on its exceptional leg. An open restriction followed by an étale exceptional leg gives two vertically composable cartesian squares.

The map `openEtalePurity` first decomposes the ordinary pullback of the composite. It applies the étale purity comparison, the open-immersion comparison, and the inverse of the exceptional composition isomorphism. `OpenEtalePurityBaseChangeStatement` asserts that this map commutes with the ordinary and exceptional base-change maps of the outer square if the étale square preserves the normalized orientations at the tensor unit.

The proof `openEtalePurity_baseChange_of_unit` postcomposes both sides with the exceptional composition isomorphism on the fibre. The exceptional pasting identity simplifies one side, and the ordinary pasting identity simplifies the other. The remaining equality is the pasting of four commutative squares. They come from naturality of the ordinary base-change map, base change for the open comparison, the étale compatibility at the coefficient in question, and naturality of the open comparison on the fibre. Projection formula base change gives the étale compatibility at that coefficient from the hypothesis at the tensor unit.
