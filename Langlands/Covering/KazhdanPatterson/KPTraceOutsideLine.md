# Outside fixed lines in restricted product coordinates

`OutsideLine` records that the lifted level in a local coordinate of
the restricted product is compact open and that there is an irreducible
admissible isotypic model whose level-fixed space is nonzero and of
dimension at most one.

`traceLocalHomeomorph` identifies a finite coordinate with the twisted
local group endowed with its splitting topology. `traceLocalEquiv_embedding`
checks compatibility with the adelic embeddings. Pulling back a local
model along this homeomorphism preserves admissibility and irreducibility.
Every intertwiner still intertwines after the change of group, so its
image and the spanning property are preserved. The fixed space of the
pullback is the fixed space for the transported subgroup. At tame places
`traceLocalEquiv_level` identifies the latter with the normalized integral
splitting. Thus `outsideLine_of_tame` transfers a tame fixed line together
with openness and compactness of the level.

Under Mezo's first assumption in rank $r+1$ with $r>0$, take a member of
the spherical cuspidal family, bicontinuous completion identifications
and uniformizers outside the selected set. If all those finite places are
tame and the finite-place global lift holds there, `outsideLine_cuspidal`
applies `hasTameLine_cuspidal` and this transport at every unselected
nonarchimedean coordinate.
