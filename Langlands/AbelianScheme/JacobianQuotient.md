# Abelian varieties over infinite fields are quotients of Jacobians

`Langlands.AbelianScheme.jacobianQuotient` proves `JacobianQuotientStatement.{u}`
for every universe `u`. Given an abelian scheme `A` over an infinite field `k`,
it produces a smooth proper geometrically connected curve `c : C ⟶ Spec k`,
an Albanese pair `(J, F)` for `c` with `F : C ×_k C ⟶ J`, and a homomorphism
`f : J ⟶ A` whose underlying morphism of schemes is surjective.

## Proof

The proof applies `jacobianQuotient_of_curveStatements` from
`Langlands.AbelianScheme.JacobianQuotientReduction`. Its inputs supply the
curve, its Albanese pair, and the surjectivity of the induced homomorphism.

1. `connectedMultiplicationPreimageCurve` gives a smooth proper geometrically
   connected curve `C` and a `k`-morphism `i : C ⟶ A` such that the preimage
   `A ×_{[n], A, i} C` is geometrically connected whenever `(n : k) ≠ 0`.
   In dimension zero it takes the projective line, in dimension one it takes
   `A`, and in higher dimension it uses successive Bertini sections and
   connectedness of ample divisors in the multiplication preimages.
2. `curveAlbaneseExistence_of_curveJacobianStatements` supplies the Albanese
   pair. It uses `curveJacobianHomExtStatement` for uniqueness of the
   factorization through the Jacobian and `curveJacobianFactorization` for its
   existence: every `k`-morphism `C ×_k C ⟶ B` to an abelian scheme that
   vanishes on the diagonal factors through the Jacobian difference map by a
   homomorphism.
3. The reduction applies the Albanese property to the difference map
   `(P, Q) ↦ i(P) − i(Q)`, which is a `k`-morphism and vanishes on the
   diagonal. It obtains `f : J ⟶ A` whose composite with `F` is that map.
   `connectedMultiplicationPreimageGeneration` uses the geometric
   connectedness from step 1 to prove `Surjective (hom f)` for this
   factorization.

## Source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021
(`milne-jacobian-varieties-1986-author-2021`), Theorem 10.1 and its proof
(PDF pp. 33–35). The base-point-free Albanese property is Proposition 6.4
and Remark 6.5 (PDF pp. 20–21).
