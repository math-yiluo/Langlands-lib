# Uniqueness of the Galois action on the building of a base change

The theorem `galoisBuildingActionUniqueness` proves
`GaloisBuildingActionUniquenessStatement` from
[GaloisAction.md](GaloisAction.md). It identifies any two semilinear
Galois actions on the reduced building \(B(G_l)\) in a valid KP building
assignment.

For each \(\sigma\), form \(\Phi=\rho'(\sigma)\circ\rho(\sigma^{-1})\).
Both factors are building isomorphisms by the action hypotheses, so
`ValuationBuildingData.IsBuildingIso.trans` makes \(\Phi\) one as well.
The semilinearity equations conjugate a rational point \(g\) first by
\(\sigma^{-1}\) and then by \(\sigma\). The identities
`rationalConjugate_mul` and `rationalConjugate_one` reduce this composite
to \(g\), giving equivariance for the identity on \(G(l)\).

Apply `equivariantBuildingAutomorphism` over \(l\) to \(G_l\), which is
connected reductive by `isConnectedReductive_baseChanged` and affine by
`isAffineHom_baseChanged`. It gives \(\Phi=\mathrm{id}\). Evaluating at
\(\rho(\sigma)(y)\) gives \(\rho'(\sigma)(y)=\rho(\sigma)(y)\), since
`map_inv` identifies \(\rho(\sigma^{-1})\) with the inverse permutation.
Extensionality of equivalences and of monoid homomorphisms now gives
\(\rho=\rho'\).

The semilinearity law comes from Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach* (Cambridge, 2023), Axiom 4.1.17 (printed p. 162, PDF p.
193) and the opening of §9.2.1 (printed p. 325, PDF p. 356).
The building-isomorphism form of rigidity used here is the extension
of Corollary 4.2.21 (printed p. 175, PDF p. 206) proved in
[EquivariantRigidityProof.md](EquivariantRigidityProof.md).
The book is registered as `kaletha-prasad-2023-bruhat-tits-new-approach`
(SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
The authors' *Corrections and additions* of 1 November 2024,
`kaletha-prasad-2024-corrections`
(SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`),
replace the proof of the corollary on PDF p. 29. The uniqueness
argument is the deduction from rigidity described in the statement's
companion page.
