# Naturality of the finite-level image computation in the lattice

The module `Langlands.Stabilization.Elliptic.TorusShaNatural` shows that the identification
`TorusShaImage.cokernelEquiv` of the idèle-class tensor cokernel with first homology modulo
corestrictions is natural in the representation $X$.

`quotMap` is the map of quotient modules induced by a linear map. For a morphism of
representations $\varphi : X \to Y$ of a finite group, `tateMap` and `homologyMap` are the induced
maps on $\hat H^{-2}$ modulo corestrictions and on first homology modulo corestrictions (both
well defined by naturality of corestriction: the Library's `corestriction_naturality` and
`groupHomology.map_comp`), and `homologyQuotientEquiv_natural` compares them through the natural
isomorphism `TateCohomology.isoGroupHomology`.

For a finite Galois extension $E/F$, `quot_tensor_comm` records that $q \otimes \varphi$ commutes
with the quotient $q : J_E \to C_E$, so that $\varphi$ induces `zeroMap` on degree-zero Tate
cohomology of $C_E \otimes -$ modulo the image of $J_E \otimes -$, and `cokMap` on invariants of
$C_E \otimes -$ modulo the image of the invariants of $J_E \otimes -$.
`zeroCokernelAddEquiv_natural` (naturality of the degree-zero class, the Library's
`zeroClass_naturality`), `thetaQuotientEquiv_natural` (naturality of the cup product with the
fundamental class, `tensorCup_naturality`) and `cokernelEquiv_symm_natural` combine into
`cokernelEquiv_natural`:

$$\text{cokernelEquiv}_Y \circ \text{cokMap}\,\varphi = \text{homologyMap}\,\varphi \circ
\text{cokernelEquiv}_X.$$
