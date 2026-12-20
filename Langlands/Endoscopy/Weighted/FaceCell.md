# Integral cocharacters for the faces of the centralizer

The descent in J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §4.4, pp. 143–147, uses the inverse images of the face Levis in
the simply connected cover of the derived group of the connected
centralizer. To apply Iwasawa decomposition for integral cocharacters,
one needs a single model on which all the faces can be realized. This
module constructs the model and the cocharacters from the data in
`CentralizerCover` and `FaceCover`.

## A common model

Write $D$ for the connected centralizer, $R$ for the given Levi and
$J:D_{\mathrm{sc}}\to D$ for the cover map followed by inclusion of the
derived group. `CentralizerCover.TorusModel` retains a reductive model
$\mathcal S$ of the cover, an integral extension of $J$ and an integral
maximal torus mapping into this model. The generic torus factors through
$R_{\mathrm{sc}}=J^{-1}(R)$. The integral points of $\mathcal S$ agree
with the specified level of the cover. No identification between two
models solely from equality of their integral points is used.

`exists_torusModel` applies `simplyConnectedCoverModel` to the given
maximal torus of $D$ and its model. The resulting torus maps into $R$
since the original torus does. The representing property of the
inverse image supplies the factorization through $R_{\mathrm{sc}}$.

## A face on this model

For a face Levi $L_Q$ cut out by a cocharacter $\mu$ of $D$,
`TorusModel.Cell` consists of an integral cocharacter $\chi$ of
$\mathcal S$ and an isomorphism from the centralizer of its generic
fibre to $J^{-1}(L_Q)$ over the cover. In addition the dynamic
unipotent subgroup of $J\circ\chi_F$ equals that of $\mu$.

`exists_cell` uses `CoverPreimage.exists_preimage_cocharacter` to
obtain a cocharacter of $J^{-1}(L_Q)$ with the required centralizer
and unipotent property. The lifted maximal torus lies in this Levi
because $R_{\mathrm{sc}}$ does. `IntegralModel.torusCentralizerTorusModel`
then gives a reductive model of the Levi with a homomorphism to
$\mathcal S$. The cocharacter is central in the Levi and hence extends
by `IntegralModel.exists_cocharacter_of_central`. Composition with the
model homomorphism gives $\chi$. The isomorphism follows from the two
representations of its generic centralizer.

The rational point lemmas `levi_map`, `radical_map` and `level_iff`
follow from commutation with the inclusions, functoriality of the
dynamic unipotent subgroup, and the common level. Affineness and local
finite type for the cell Levi follow from its closed immersion into the
smooth affine cover. These conclusions apply separately to every face
using the same $\mathcal S$.
