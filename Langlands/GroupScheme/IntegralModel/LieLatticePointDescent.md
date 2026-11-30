# Descent of Lie lattices through points over a square of coefficient rings

Lean module: `Langlands.GroupScheme.IntegralModel.LieLatticePointDescent`.

Let `R` be a domain with fraction field `K`, `M` an integral model over `R` of an affine group
`G` over `K`, and `A ⊇ R` a domain with fraction field `L ⊇ K` such that `A ∩ K = R` inside `L`.
The module proves that the Lie lattice `Lie(M)` is cut out by the Lie lattice of the base change
`M ⊗_R A`: a tangent vector of `G` lies in `Lie(M)` as soon as its image in `Lie(G_L)` lies in
`Lie(M ⊗_R A)`. For `R = 𝒪_F` and `A` the integers of the maximal unramified extension this is
the Lie-algebra form of the description of `𝒪_F`-points of a model as the Galois-fixed
`𝒪_K`-points (compare Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023, Fact 2.10.16).
The formulation and proofs are internal.

## Points of affine schemes with coefficients

Namespace `AffinePointDescent`, for an affine group `G` over `Spec R` and `R`-algebras `S`, `S'`:

- `coordIso`, `coord`: the identification of `G` with the spectrum of its coordinate algebra and
  the algebra map `coord x : 𝒪(G) → S` of a point `x ∈ G(S)`; `map_coord`, `coord_injective`
  and `coord_affineMap` (naturality in the coefficient algebra).
- `affineMap_injective`: extension of coefficients along an injective algebra map is injective
  on points.
- `exists_affineMap_eq`: a point over `S'` whose coordinate map takes values in the image of an
  injective `f : S → S'` comes from a point over `S`.
- `exists_affineMap_eq_of_square`: for `f : S → T` injective and `g : T → T'`, `f' : S' → T'`
  such that every `c ∈ T` with `g c ∈ range f'` lies in `range f`, a point over `T` whose image
  over `T'` comes from `S'` comes from `S`. The proof applies `exists_affineMap_eq` to the
  coordinates.

## Lie lattices

Namespace `IntegralModel`:

- `affineBaseChangeEquiv_lieMap`: the point of `M` over `K[ε]` underlying the generic image of an
  integral tangent point `W` is the coefficient extension of `W` along `R[ε] → K[ε]`.
- `mem_lieLattice_of_affineBaseChangeEquiv_eq`: a generic tangent vector `X` lies in `Lie(M)` if
  its point of `M` over `K[ε]` comes from a point `w` over `R[ε]`. The point `w` reduces to the
  identity modulo `ε` because its image over `K` does and `R → K` is injective
  (`AffinePointDescent.affineMap_injective`), so `w` is an integral tangent point whose generic
  image is `X`.
- `mem_lieLattice_of_baseChangeMap_mem_of_range_iff A L hintersection X hX`: the descent
  statement above, with
  `hintersection : ∀ x : K, algebraMap K L x ∈ range (algebraMap A L) ↔ x ∈ range (algebraMap R K)`.
  Proof: an integral tangent point `Z` of `M ⊗_R A` with generic image the base change of `X`
  gives, through the comparison `affineBaseChangeEquiv_baseChangeGenericIso`, a square of
  coefficient algebras `R[ε] → K[ε] → L[ε] ← A[ε]` in which the point of `M` attached to `X` over
  `K[ε]` becomes, over `L[ε]`, a point coming from `A[ε]`. The dual-number form of
  `hintersection` and `AffinePointDescent.exists_affineMap_eq_of_square` produce a point over
  `R[ε]`, and `mem_lieLattice_of_affineBaseChangeEquiv_eq` concludes.
