# The dimension bound from the endoscopic root norms

The root table in Waldspurger, *L’endoscopie tordue n’est pas si
tordue, intégrales orbitales*, §3.3, manuscript p. 27, allows the
pullback of an endoscopic root to be a norm or twice a norm. This is
`DiagramReference.HasRootNorms` on the actual geometric reference tori.
The module proves that, with this hypothesis, the two numerical bounds
used for the compact argument in *A propos du lemme fondamental pondéré
tordu*, §§5.1–5.4, follow from the ambient twisted Levi model. The
numerical convention is that of §4.3 (3) of the former manuscript.

## Comparing roots

Work over an algebraically closed field. A map of split tori surjective
on points gives an injective pullback of characters. Indeed, equal
pullbacks agree on points, hence the two characters agree on every
point of the target. Smoothness and extensionality on rational points
give equality of the morphisms.

`rootEmbedding` chooses one source root for each endoscopic root by the
norm condition. If two choices have the same index and use the same
multiplier, injectivity of pullback identifies the endoscopic roots.
If the multipliers differ, the same injectivity makes one endoscopic
root twice the other, which is impossible for a reduced root datum.
This proves injectivity of the choice. The argument needs no uniqueness
of the source root within an orbit.

## Lie dimensions and the residue characteristic

Use `rootDatumExistence` for both split maximal tori. Their root-index
sets identify with the actual roots, so the embedding compares their
cardinalities. The character injection also compares the ranks of the
tori. `IsRootDatumOf.finrank_lie_eq_torus_add_card` expresses each Lie
dimension as the sum of the torus dimension and the root count.

For a diagram over the local field the separable closure is algebraically
closed in characteristic zero. The quotient condition for `D.ξ` gives
surjectivity on rational points over that closure via the coefficient
point equivalences. Base change preserves maximality and Lie dimension.
Thus `dimension_le_of_norms` bounds the Lie dimension of `D.H` by that
of `D.G`. The closed Levi inclusion in the original group has injective
differential. Applying `bounds_of_dimension_le` gives `bounds_of_norms`
with no extra prime hypothesis. The geometric root table remains an
explicit hypothesis on the reference diagram.
