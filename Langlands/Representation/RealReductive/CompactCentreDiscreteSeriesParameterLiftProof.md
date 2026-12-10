# Lifting regular parameters across the compact central product

The proof takes the differential \(\eta\) of the torus character and
extends the derived form \(\nu\) by \(\eta\) via `extendCartanForm`.
Every root on the full Cartan comes from a derived root by pullback.
The root-pairing identity transfers regularity and identifies the
positive roots selected by the two forms. Injectivity of pullback then
identifies the full half sum with the pullback of the derived half sum.
This gives `extendCartanForm_sub_rho`.

The derived and torus characters agree on the overlap, so their product
descends by `exists_cartanCharacter_of_agreement`. The differential of the
descended character is the extension of \(\nu-\rho_D\) by \(\eta\), which
the shift identity identifies with \(\lambda-\rho_G\). The positive-system
clause of `CompactCartanCharacterDataStatement` and the sign of the root
pairings give the dominance and shifted integrality required of a
Harish-Chandra parameter.

The shifted lattice and positive-system selection are those of Schmid
(1975), printed p. 536, including (1.1). The compact central product
appears in Borel–Wallach (2000), II.5.4, printed p. 41.
