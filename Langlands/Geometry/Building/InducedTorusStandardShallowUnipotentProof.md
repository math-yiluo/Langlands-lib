# Unipotence of shallow standard special fibres of induced tori: proof

`inducedTorusStandardShallowUnipotent` proves
`InducedTorusStandardShallowUnipotentStatement`. Let \(F\) be a
nonarchimedean local field, \(K=\texttt{inertiaFixedField}\ F\) and
\(\mathcal O=\texttt{fixedFieldIntegers}\ F\) with residue field
\(\kappa\). Let \(S\) be an induced torus over \(K\) and \(0<r<1\). For
every smooth model \(M\) of \(S\) over \(\mathcal O\) whose integral
points are `localTorusFiltration F S hS r`, the theorem shows that the
special fibre `M.specialFibre` is unipotent. No restriction on the
ramification of \(S\) or on the residue characteristic is imposed.

## Proof

Write \(p\) for `ringChar κ`. The residue field \(\kappa\) is
algebraically closed by `fixedFieldResidueIsAlgClosure`, and
\(\mathcal O\) is a Henselian local ring by
`fixedFieldIntegers_strictHenselian`.
`InducedTorusStandardShallowUnipotent.residueChar_prime` shows that \(p\)
is prime: it is the characteristic of the finite residue field of \(F\),
which embeds in \(\kappa\) by `residueToFixedField`.

1. *A comparison model.*
   `InducedTorusShallow.exists_model_reduction_pPower` gives a smooth
   model \(N\) of \(S\) whose integral points are
   `localGeometricCharacterCongruence F S r` and whose reduction of each
   integral section \(y\) satisfies \(\bar y^{\,p^n}=1\) for some \(n\).
2. *Equal point groups.* Since \(r>0\) and \(S\) is induced,
   `localTorusFiltration_eq_geometric_of_induced` identifies
   `localTorusFiltration F S hS r` with
   `localGeometricCharacterCongruence F S r`. Hence \(N\) and \(M\) have
   the same integral points in \(S(K)\).
3. *A model homomorphism.* The identity of \(S\) carries the integral
   points of \(N\) into those of \(M\). As \(N\) is smooth,
   `exists_hom_of_map_integralPoints_le`, applied to
   `IntegralModel.smoothHomExtension`, extends the identity to a model
   homomorphism \(\varphi\colon N\to M\).
4. *Every residue point is a \(p\)-power torsion point.* Let \(t\) be a
   \(\kappa\)-point of the special fibre of \(M\). Smooth Henselian
   lifting, `IntegralModel.reduction_surjective`, gives an integral
   section \(x\) of \(M\) reducing to \(t\). Its generic point lies in
   the integral points of \(N\), so it is the generic point of an
   integral section \(y\) of \(N\). By
   `IntegralModel.Hom.integralPointMap_naturality`, \(\varphi(y)\) and
   \(x\) have the same generic point, so \(\varphi(y)=x\) by
   `IntegralModel.integralPointMap_injective`.
   `IntegralModel.Hom.reduction_naturality` writes \(t\) as the image of
   \(\bar y\) under the special-fibre map of \(\varphi\), a group
   homomorphism on \(\kappa\)-points. Hence \(t^{p^n}=1\) when
   \(\bar y^{\,p^n}=1\).
5. *Unipotence.* `InducedTorusStandardShallowUnipotent.unipotent_of_pPower_points`
   shows that a smooth affine group \(G\) over an algebraically closed
   field \(k\) of characteristic \(p\) is unipotent when each of its
   \(k\)-points is killed by a power of \(p\). In a representation
   \(\rho\) of \(G\), a point \(g\) with \(g^{p^m}=1\) gives
   \((\rho(g)-1)^{p^m}=\rho(g)^{p^m}-1=0\) by
   `sub_pow_char_pow_of_commute`. Since \(G\) is reduced
   (`SmoothReducedProof.isReduced_of_smooth_over_field`),
   `isIso_of_forall_rationalPoint_factors` lets
   `perfectFieldUnipotentRationalPoints` turn these matrix identities
   on rational points into unipotence of \(G\). The private lemma
   `unipotent_of_pPower_points` of `TorusFiltration.PositiveUnipotentProof`
   makes the same argument. Step 4 supplies its hypothesis for
   `M.specialFibre`.

## Source

Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*
(Cambridge University Press, 2023), Proposition B.3.6(2) and its proof,
printed pp. 658–659 (one-based PDF pp. 689–690). The source deduces
unipotence from a filtration with additive successive quotients. The Lean
proof instead uses the \(p\)-power identity of
`InducedTorusShallow.exists_model_reduction_pPower` on all residue points.
[Statement](InducedTorusStandardShallowUnipotentStatement.md)
[Induced-torus example](TorusFiltration/RadicalStatement.md)

- Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`
- SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`
