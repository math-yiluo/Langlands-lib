# Framed tests for the twisted fixed group

`Langlands.Ngo.Cameral.FixedSheaf.framed` gives the local representative
of the sheaf of fixed families. Write $B$ for the twisted base. Given a
scheme $W$ over $B$ and a section $s$ of the twisting torsor on $W$, the
split parameter `FixedChart.param` defines a map from $W$ to the split
quotient. Pull back the group of a split `FixedModel` by this map. Its
underlying scheme represents the restriction of the sheaf for the original
torsor to schemes over $W$.

On an affine test over $W$, put the parameter into split coordinates using
the restriction of $s$. First apply `FixedChart.equiv`, then the inverse
of `FixedModel.pointsIso`. Composing with the isomorphism of the test
with the spectrum of its global sections gives the point of the split
group in `splitEquiv`. Naturality follows from the two affine comparisons
and the natural map to the spectrum of global sections. The parameter
commutes with restriction, so the slice adjunction identifies this point
with a morphism into the pullback group. The resulting equivalence
`affinePoint` is natural on all affine tests. The full subcategory of affine
tests is cover-dense by affine open covers. `rep_of_affine` uses this density
to extend the isomorphism of sheaves from that subcategory.

`reframe_bijective` proves a separate comparison for every auxiliary torsor
inducing the twisting torsor. For the fppf topology the affine tests admitting
a section of the auxiliary torsor are cover-dense. Indeed, first take an
étale trivializing cover and then an affine open cover. On such tests
`FixedChart.equiv_reframe` identifies the family map with the identity in
the two compatible split charts. Thus the natural transformation `change`
is an isomorphism by `Functor.IsCoverDense.iso_of_restrict_iso`. To return
from the slice over $B$ to a general parameter over the original scheme,
`equiv_map` compares the two descriptions along the identity of the test
scheme. The proof uses no section on the general test.

These are internal local comparisons for the twisted fixed group inspired
by Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §2.4.4.
