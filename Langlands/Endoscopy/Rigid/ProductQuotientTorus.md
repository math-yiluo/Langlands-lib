# The quotient of a product of two tori by a Galois-stable set of pairs of points

Module `Langlands.Endoscopy.Rigid.ProductQuotientTorus`.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6 (second assertion). The proof works with the quotient of `S₁ × S₂` by the
antidiagonally embedded centre of `G`. This module constructs such quotients over `F` in general.
The results are derived; they are not stated in this form in the source.

## Setting

`F` is a field, `K` a separable closure of `F` (`[IsSepClosure F K]` for the existence result),
`S₁`, `S₂` commutative group schemes over `F`, and `CommGroupScheme.prod S₁ S₂` their product,
with factor inclusions `CommGroupScheme.prodInl` and `CommGroupScheme.prodInr`. `P` is a set of
pairs `(s₁, s₂)` of `K`-points (`affinePoints Sᵢ.toGrp (CommAlgCat.of F K)`). It is Galois-stable:
`hP : ∀ σ, ∀ x ∈ P, (σ • x.1, σ • x.2) ∈ P`.

## Contents

- `productPointSet S₁ S₂ P`: the set of `K`-points `inl(s₁) · inr(s₂)` of `S₁ × S₂` for
  `(s₁, s₂) ∈ P`.
- `productPointSet_galois`: if `P` is Galois-stable, so is `productPointSet S₁ S₂ P`. Proof: the
  Galois action on `K`-points is multiplicative (`smul_mul'`) and commutes with the maps on points
  induced by the morphisms `inl` and `inr` (a private lemma `affinePointsTarget_smul'`).
- `exists_productQuotient S₁ S₂ h₁ h₂ P hP` (**the quotient torus**): if `S₁` and `S₂` are tori,
  there are a torus `V` over `F`, a homomorphism `p : S₁ × S₂ ⟶ V` and an isomorphism
  `e : Hom(L, ℤ) ≃+ X_*(V_K)`, where `L = pointAnnihilator (S₁ × S₂) (productPointSet S₁ S₂ P)`
  is the lattice of characters of `(S₁ × S₂)_K` trivial on these points. The isomorphism `e` is
  Galois-equivariant for the dual of the Galois representation on `L`. On cocharacters,
  `p_*(ν) = e(characterRestriction (S₁ × S₂) L ν)`. Finally, `p(inl s₁) · p(inr s₂) = 1` for every
  `(s₁, s₂) ∈ P`, stated with the maps on `K`-points of `prodInl S₁ S₂ ≫ p` and
  `prodInr S₁ S₂ ≫ p`. Proof: `exists_pointQuotient` applied to the torus `S₁ × S₂`
  (`IsTorus.tensor`) and the Galois-stable set `productPointSet S₁ S₂ P`; the last claim is its
  vanishing statement at `inl(s₁) · inr(s₂)`, split by multiplicativity of the map on points.

## Use

The last property is the kernel hypothesis of `exists_hom_factor_of_points`
(module `Langlands.Endoscopy.Rigid.TorusPointFactorization`). Through it, the quotient torus of
Langlands–Shelstad's relative invariant maps to `V`.
