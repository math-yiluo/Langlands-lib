# Purity at a point fibre

Let an open immersion precede the étale exceptional leg of a cohomological correspondence. Suppose the composite has a fibre consisting of the chosen rational point. In the pullback of the étale leg to the base point of this fibre, the rational point gives a section of the étale projection. Its composite with that projection is the identity because the base point is terminal.

`EtaleFibrePurityOfPointSheetStatement` reduces the comparison for the fibre of the composite to two equations. `EtaleUnitBaseChangeStatement` requires exceptional base change along the étale square to preserve the orientations at the tensor units. `PointSheetPurityStatement` requires the purity comparison for the open point section followed by the étale projection to agree with the identity comparison on the chosen coefficient.

The proof `etaleFibrePurity_of_pointSheet` uses the ordinary and exceptional base-change comparison for the two pasted squares. It uses the point-fibre description of the exceptional counit and the identity law for the composition isomorphisms of ordinary inverse image. The normalized purity comparison on the point section joins these two identities. Cancelling the ordinary composition isomorphism for the original open immersion and étale leg gives `EtaleFibrePurityStatement`.
