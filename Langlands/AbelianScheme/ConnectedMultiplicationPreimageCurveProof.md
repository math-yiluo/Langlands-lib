# Curves with geometrically connected preimages under multiplication

The module `Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveProof` proves the
proposition `Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveStatement`
(module `ConnectedMultiplicationPreimageCurveStatement`):

- `Langlands.AbelianScheme.connectedMultiplicationPreimageCurve :
  ConnectedMultiplicationPreimageCurveStatement.{u}`.

In words: for every infinite field `k` and every abelian scheme `A` over `Spec k` there are a
scheme `C`, a morphism `c : C ⟶ Spec k` with `IsSmoothProperCurve c` (smooth of relative
dimension one, proper and geometrically connected) and a `k`-morphism `i : C ⟶ A` such that,
for every natural number `n` with `(n : k) ≠ 0`, the preimage `A ×_{[n], A, i} C` of the curve
under multiplication by `n` is geometrically connected over `k`.

## Proof

The theorem applies
`Langlands.AbelianScheme.connectedMultiplicationPreimageCurve_of_bertini_of_ampleDivisorConnected`
from `Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveReduction` to two Library
proofs.

1. `Langlands.AlgebraicGeometry.Picard.infiniteFieldBertiniSmoothSection`
   (module `Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionProof`)
   proves `InfiniteFieldBertiniSmoothSectionStatement`. Given a smooth proper scheme `X` of
   relative dimension `d + 1` over an infinite field `k` and an ample line bundle `L` on `X`,
   it gives a section `s` of `L ^ n` with `n ≥ 1` and a closed immersion `j : Y ⟶ X` whose
   image equals the vanishing locus of `s`. The scheme `Y` is smooth over `k` of relative
   dimension `d`.
2. `Langlands.AlgebraicGeometry.Picard.ampleDivisorGeometricallyConnected`
   (module `Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedProof`)
   proves `AmpleDivisorGeometricallyConnectedStatement`. Let `W` be smooth, proper and
   geometrically connected over a field, of relative dimension `d + 2`. For a section `t` of
   a positive power of an ample line bundle on `W`, every closed immersion `j : Y ⟶ W` whose
   image equals the entire vanishing locus of `t` has geometrically connected source over
   the field.

In dimension zero, the curve is the projective line mapped to the origin of `A`. The theorem
`isSmoothProperCurve_projectiveLine` is declared in
`Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveReduction` and uses the
smoothness and geometric connectedness instances from
`Langlands.AlgebraicGeometry.ProjectiveSpace.SmoothGeometricallyConnected`.

In dimension one the reduction takes `C = A` with the identity morphism. In higher
dimension it cuts out `C` by successive Bertini sections of powers of an ample line bundle.
For each multiplication map with `(n : k) ≠ 0`, the preimage of the current smooth section
is finite étale over that section. At each cut, the second input applies to the pulled-back
ample line bundle and section on the smooth proper geometrically connected source of dimension
at least two, giving geometric connectedness of the next preimage.

## Source

J. S. Milne, *Jacobian varieties* (registered as `milne-jacobian-varieties-1986-author-2021`),
proof of Theorem 10.1 with Lemmas 10.2 and 10.3, PDF pp. 33–34.
