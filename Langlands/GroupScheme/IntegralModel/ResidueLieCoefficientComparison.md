# Coefficient conjugation and residue Lie reduction

Let \(R \to A\) be a local homomorphism of local domains with fraction fields \(K\) and
\(L\), compatible with \(K \to L\), and with residue fields \(k\) and \(\kappa\). Let
\(G\) be an affine group scheme over \(K\), \(M\) an integral model of \(G\) over \(R\),
\(M_A\) = `M.baseChange A L` the model with extended coefficients, and \(M_k\) the special
fibre of \(M\).

## Declarations

- `residueLie_genericFibre_isAffineHom` and `residueLie_specialFibre_isAffineHom` record
  that \(G_L\) and \((M_k)_\kappa\) are affine; they are used as local instances.
- `residueBaseChangeLie` sends an integral Lie vector \(X\) of \(M_A\), an
  \(A[\varepsilon]\)-point of \(M_A\) whose image under \(\varepsilon \mapsto 0\) is the
  identity (`LieModule`, the dual-number Lie kernel), to its
  reduction (`lieReduction`) in \(\operatorname{Lie}\) of the special fibre of \(M_A\) and
  transports it to the dual-number Lie kernel \(\operatorname{Lie}((M_k)_\kappa)\) by the
  inverse of the actual special-fibre comparison `specialFibreBaseChangeIso`
  \((M_k)_\kappa \cong (M_A)_\kappa\).
- `residueBaseChangeLie_coefficientConjugateLie`: for an \(R\)-algebra automorphism
  \(\alpha\) of \(A\) with induced \(k\)-algebra automorphism \(\bar\alpha\) of \(\kappa\)
  (`IsLocalRing.ResidueField.mapAlgEquiv' α`),
  \[
    \texttt{residueBaseChangeLie}(\texttt{coefficientConjugateLie}\ \alpha\ X)
      = \bar\alpha \cdot \texttt{residueBaseChangeLie}(X),
  \]
  where \(\bar\alpha\) acts on \(\operatorname{Lie}((M_k)_\kappa)\) by
  `Lie.baseChangeGaloisEquiv`. So reduction followed by transport intertwines coefficient
  conjugation on integral Lie vectors with the action of the residue automorphism on the
  Lie algebra of the residue-field extension of the original special fibre.

## Proof

A dual-number point of \((M_k)_\kappa\) is determined by its projection along both
pullbacks to the original group scheme \(M\), since its composite to the base is fixed. The
projection of a reduced and transported tangent is obtained by precomposing the projection
of the original tangent with the dual-number residue map \(\operatorname{Spec}\kappa[\varepsilon]
\to \operatorname{Spec} A[\varepsilon]\): this is the coefficient square of
`specialFibreBaseChangeIso` (`specialFibreBaseChangeIso_fst_fst`) together with the
compatibility of `lieReduction` with the first projection. Coefficient conjugation acts on
the projection by precomposition with \(\alpha\) on both dual-number coordinates
(`coefficientConjugateLie_fst`), and `Lie.baseChangeGaloisEquiv` acts by precomposition with
\(\bar\alpha\). The residue map intertwines \(\alpha\) and \(\bar\alpha\) on both
coordinates, so the two projections agree, and hence so do the two Lie vectors.

## Sources

The comparison supplies the Lie-side coefficient calculation for the torus quotients in
Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition B.10.17
(printed p. 695), read with Remark 2.10.8 (printed p. 123) for the Lie algebra of an integral
model and its special fibre, and with the authors' corrections of 1 November 2024, p. 50.
