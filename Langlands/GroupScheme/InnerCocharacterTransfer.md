# Dominant transfer of a cocharacter for an adjoint-valued inner twist

`Langlands.GroupScheme.innerCocharacterTransfer` proves `InnerCocharacterTransferStatement`.
Write $G^*$ for the quasi-split model and $B$ for the given Borel subgroup of $G^*$.

## Lifting the discrepancies

The given inner identification over a finite Galois extension has a cocycle in
$G^*_{\mathrm{ad}}$. The proof of `liftValues` adapts the residue-field argument of
`IsCentralIsogeny.exists_finiteGalois_coefficient_lifts` to the adjoint quotient. This
quotient is surjective and locally of finite presentation, so the fibre at each cocycle
value has a closed point with finite residue extension. Embed these extensions into one
algebraic closure, take their finite compositum and pass to a finite Galois extension
$L/K$ containing it. Characteristic zero supplies separability.

`liftedIso` refines the local identification $\varphi$ to this cover. By the refinement
formula for cocycle values and `IsAdjointQuotient.innerAction_act_lift`, each Galois
change of $\varphi$ is given by conjugation by an individual $g_\sigma\in G^*(L)$.
The point formula holds on all test schemes over the cover.

## Descending a dominant cocharacter

Transport $m$ through $\varphi^{-1}$ and use the canonical base change identification
of the multiplicative group to obtain a cocharacter $\chi$ of $G^*_L$. The point
calculation in `transportPoints` and `transportConjugate` adapts the argument in
`Rational.QuasiSplitIsotropicTwistSplitLineReduction`. For a single automorphism
$\sigma$, naturality of $\varphi^{-1}$ and the formula for $g_\sigma$ show that the
Galois translate of $\chi$ is conjugate to $\chi$.

Choose a rational maximal torus in $B$. Over $L$, `borelCocharacterConjugacy` gives a
conjugate $\psi$ in this torus with $B_L\subset P(\psi)$. The Galois translates of
$\psi$ still satisfy this containment by compatibility of the dynamic parabolic with
transport. They are conjugate to $\psi$, so uniqueness in the same Borel pair implies
that $\psi$ is invariant. `dominantTransfer` applies `GaloisCocharacterDescent.descend`
to obtain $\nu$ over $K$. It descends $B\subset P(\nu)$ by fpqc reflection of
containment in the affine representative of the parabolic.

## Aligning the identifications

Choose $u\in G^*(L)$ taking the extension of $\nu$ to $\chi$ by conjugation.
`alignedPoints` expresses this relation in the original point functors. Then `align`
replaces $\varphi$ by $\varphi\circ\operatorname{Int}(u)$, which carries $\nu$ to $m$.
The new change of identification for $\sigma$ is conjugation by
$u^{-1}g_\sigma\sigma(u)$. Both identifications agree on $\nu$ on every test scheme,
so injectivity gives the required centralizer membership.
