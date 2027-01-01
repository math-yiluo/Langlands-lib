# Proof of the spectral comparison for the residual

`descentSpectral` proves `DescentSpectralStatement` for a fixed host,
assuming `DescentResidualStatement` and `Host.Premises`. At each admissible
level, apply the residual premise to the selected occurrence with the
`Reduction` supplied by `Host.Premises.descent`. The first two conclusions
give finiteness of the exceptional set and comparison on its complement.
Use the comparison at all levels to form `Host.situation` and give both
the comparison and the finiteness proof to `Host.Premises.spectral`.
The resulting inputs refer to the same exceptional classes and orbital
expansions as the original level data.

Use the single-situation conclusion of `Spectral.Theorem.closing`, with
`tripletDescent` supplying its Levi descent premise. This gives the global
identities, including equality of orbital coefficient vectors on the
exceptional set and distribution equality for every class. Restrict the
latter equality to the exceptional set in each level. The last equivalence
of `DescentResidualStatement` now gives equality for every global parameter
of that occurrence. In Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.3.5 reduces the comparison to exceptional
classes, and VII.3.6 recovers the parameter identity from the class
identity (pp. 792–794). The intervening class identity is X.8.5(1)
(p. 1247).
