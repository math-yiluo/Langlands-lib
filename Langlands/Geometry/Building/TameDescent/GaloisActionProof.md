# Galois action on the reduced building

`galoisBuildingAction` proves `GaloisBuildingActionStatement` by
constructing a semilinear building isomorphism for each field
automorphism and using equivariant rigidity to make the choices into
an action. [Statement](GaloisAction.md)

## Invariance of the extended valuation

The proof uses the given local-field structures on \(F\) and \(l\). Their
real-valued ultrametric norms, given by `LocalGalois.localNormedField`,
represent the two valuative relations. By `IsValuationExtension F l`,
the restriction of the norm of \(l\) is equivalent to the norm of \(F\).
`AbsoluteValue.isEquiv_iff_exists_rpow_eq` gives a positive real
exponent making the restriction equal to the base norm. The
ultrametric inequality ensures that the resulting power is an
absolute value. Mathlib's `spectralNorm_unique_field_norm_ext`
identifies that absolute value with the spectral norm over \(F\), and
`spectralNorm_eq_of_equiv` makes it invariant under every
\(F\)-algebra automorphism of \(l\). Positive powers preserve
comparisons, so the given valuative relation on \(l\) is invariant.

## Semilinear building isomorphisms

The canonical isomorphism `galoisDescentIso` identifies the pullback of
\(G_l\) along \(\operatorname{Spec}\sigma\) with \(G_l\).
`galoisDescentIso_baseChangeBasePoint` identifies the induced map on a
pulled-back section with `rationalConjugate F l G σ`. The proof uses
the equality of the two presentations of \(\operatorname{Spec}\sigma\)
and the equality of the section pullback conventions to apply this
point formula to `coveringPointsMap`. The `isomorphismCompatibility`
field of the valid assignment then gives a building isomorphism
\(\Phi_\sigma\) satisfying
\(\Phi_\sigma(g\cdot y)=\sigma(g)\cdot\Phi_\sigma(y)\).

## Action laws

The composition of maps semilinear for \(\sigma\) and \(\tau\) is
semilinear for \(\sigma\tau\), by `rationalConjugate_mul`. A building
isomorphism semilinear for the identity field automorphism is
\(G(l)\)-equivariant, so `equivariantBuildingAutomorphism` makes it the
identity. For any two isomorphisms semilinear for
\(\sigma\), composing each on the right with the chosen
\(\Phi_{\sigma^{-1}}\) therefore gives the identity.
Cancellation shows that the two maps agree. Applying this comparison
to \(\Phi_{\sigma\tau}\) and \(\Phi_\sigma\Phi_\tau\) gives the multiplication
law. Together with the identity law, this makes the chosen maps a
homomorphism into the permutations of \(B(G_l)\), and each map keeps
its building-isomorphism and semilinearity properties.
[Rigidity proof](EquivariantRigidityProof.md)

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`,
  SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
  Axiom 4.1.17 (PDF p. 193) gives the isomorphism compatibility.
  Section 9.2.1 (PDF p. 356) gives the semilinearity formula in the
  unramified setting. Section 12.9.1 (PDF pp. 494–495) uses uniqueness
  of the extended valuation, and Theorem 12.9.2 (PDF p. 495) uses
  the Galois action in the tame fixed-point theorem.
- Kaletha–Prasad, *Corrections and additions* (1 November 2024),
  `kaletha-prasad-2024-corrections`,
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
  The replacement proof of Corollary 4.2.21 is on PDF p. 29.
  The Library's rigidity statement is the extension of this
  corollary from equivariant isometries to equivariant building
  isomorphisms, as explained in the paired statement.
