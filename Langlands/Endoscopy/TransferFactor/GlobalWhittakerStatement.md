# Whittaker-normalized product formula

`Langlands.Endoscopy.TransferFactor.Global.GlobalWhittakerStatement`
specializes the adelic product formula to quasi-split standard endoscopy
with a global Whittaker datum. For the additive character of this datum
and the virtual representation $V=X^*(T_G)_\mathbb C-X^*(T_H)_\mathbb C$
it asserts
$$\prod_v\epsilon_L(V_v,\psi_v)=1,\qquad
\prod_v\Delta_\lambda^{(v)}(\gamma_H,\delta_v)
=\Delta_{\mathbb A}(\gamma_H,\delta).$$
Both products include equality of the terms to one almost everywhere.
The second formula is on the strongly regular adelic image locus for a
rational $\gamma_H$. `IsWhittakerFamily` in `GlobalWhittaker` spells out
the comparisons at those points. The factor convention is
$\Delta_\lambda=\epsilon_L(V,\psi)\Delta_0$ from Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, §5.3, pp. 63–65. The scalar is used
in the direction specified also in *On splitting invariants and sign
conventions in endoscopic transfer*, §5.5, p. 15.

The formula combines Langlands–Shelstad, *On the definition of transfer
factors*, §6.3 (6.3.2) and §6.4 Theorem 6.4.A and Corollary 6.4.B, with
the root number calculation in Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §4.4, proof of
Proposition 4.4.1, PDF p. 66. `HasArtinProduct` is the separate arithmetic
hypothesis for root numbers of torus character lattices. The other inputs
are `GlobalProductStatement` and its explicit premises, including global
duality from `Stabilization.Elliptic.AdelicTorusDuality`, torus localization,
naturality and variation, the orbit and independence statements, the
pairing, root and torus product statements, and `IsRealization` for the
chosen groups and datum. The rational image inside the quasi-split group
supplies the reference, so the statement needs no chosen base values.
