# Factorization through the Jacobian from sum maps on Hilbert schemes of points

The module `Langlands/AbelianScheme/CurveJacobianFactorizationReduction.lean`
derives `Langlands.AbelianScheme.CurveJacobianFactorizationStatement` (the
existence half of J. S. Milne, *Jacobian varieties*, Proposition 6.4) from
three statements about Hilbert schemes of points of a curve.

## Declarations

In the namespace `Langlands.AbelianScheme`:

- `CurveJacobianFactorizationReductionStatement`: the proposition

  ```text
  CurveHilbertDifferenceSumStatement.{u} →
    CurveHilbertLinearEquivalenceStatement.{u} →
      CurveAbelDifferenceQuotientStatement.{u} →
        CurveJacobianFactorizationStatement.{u}
  ```

  where

  - `CurveHilbertDifferenceSumStatement`
    (`Langlands/AbelianScheme/CurveHilbertDifferenceSumStatement.lean`) says
    that a `k`-morphism `φ : C ×_k C ⟶ B` to an abelian variety induces
    `Ψ : Hilb^d ×_k Hilb^d ⟶ B` with
    `Ψ(Σᵢ [xᵢ], Σᵢ [yᵢ]) = Σᵢ φ(xᵢ, yᵢ)` on split divisors;
  - `CurveHilbertLinearEquivalenceStatement`
    (`Langlands/AbelianScheme/CurveHilbertLinearEquivalenceStatement.lean`)
    says that a morphism `s : Hilb^d ×_k Y ⟶ B` satisfies
    `s(D, y) = s(D', y)` for linearly equivalent split divisors `D, D'` over
    an algebraically closed field;
  - `CurveAbelDifferenceQuotientStatement`
    (`Langlands/AbelianScheme/CurveAbelDifferenceQuotientStatement.lean`)
    says that for `d` at least some `d₀`, a morphism from
    `Hilb^d ×_k Hilb^d` to a separated `k`-scheme that is constant on the
    geometric fibres of the Abel difference map
    `(D, E) ↦ [𝒪(D) ⊗ 𝒪(E)⁻¹]` factors through `Pic⁰_{C/k}`.

- `curveJacobianFactorizationReduction`: a proof of
  `CurveJacobianFactorizationReductionStatement`. It depends on the axioms
  `propext`, `Classical.choice` and `Quot.sound` only.

In the namespace `Langlands.AbelianScheme.CurveJacobianFactorization`, for
`c : C ⟶ Spec k`:

- `isHilbertSubscheme_curveGraphDivisor`: the ideal sheaf of the graph of a
  `T`-point is a point of `Hilb^1_{C/k}(T)` (`curveGraphDivisor`);
- `isHilbertSubscheme_prod`: for `c` smooth of relative dimension one and
  separated, the product of the ideal sheaves of the graphs of `d` points
  `xᵢ : T ⟶ C` is a point of `Hilb^d_{C/k}(T)`, by induction on `d` with
  `isHilbertSubscheme_top` and `IsHilbertSubscheme.mul` of the
  `weil-conjectures` package;
- `splitDivisor`: this point, the split divisor `Σᵢ [xᵢ]`;
- `append_comp`, `prod_append`, `prod_append₂`: concatenation
  (`Fin.append`) of families of `T`-points, and the splitting of a product
  over a concatenated family (or a pair of them) into the two partial
  products;
- `diffPoint`: the `T`-point `φ ∘ (a, b)` of `B` for `T`-points `a, b` of
  `C`;
- `diffPoint_self`: if `φ` vanishes on the diagonal, `φ ∘ (a, a) = 1`.

The module proves the implication only; it does not prove the three
hypotheses.

## Proof

Assume the three statements. Let `k`, `c : C ⟶ Spec k`, `(J, F)` with
`IsCurveJacobianPair c J F`, `B` and `φ` with `φ ≫ B.X.hom = pullback.fst c c ≫ c`
and `pullback.diagonal c ≫ φ = c ≫ η[B.X].left` be given. The Jacobian pair
gives a representation `r` of `Pic⁰_{C/k}` by `J.X` with
`IsPicardZeroMul c r` and `F` the point of `J` classifying
`curveDiagonalDifference c`, the class `[P₁] - [P₂]` over `C ×_k C`. Write
`φ(a, b)` for `diffPoint` and products in groups of `T`-points.

1. `CurveAbelDifferenceQuotientStatement` for `c`, `J.X` and `r` gives
   `d₀`; put `d = d₀ + 1`. `isRepresentable_hilbertPresheaf_curve` (of the
   `weil-conjectures` package) gives objects `H` and `H₂` representing
   `Hilb^d_{C/k}` and `Hilb^{2d}_{C/k}`, and
   `CurveHilbertDifferenceSumStatement` gives difference sum maps
   `Ψ : H ⊗ H ⟶ B.X` and `Ψ₂ : H₂ ⊗ H₂ ⟶ B.X`.
2. `Ψ` is constant on geometric fibres. Let `K` be algebraically closed,
   `T = Spec K`, and `x, y, x', y'` families of `d` points of `C` over `T`
   with `𝒪(Σ[xᵢ]) 𝒪(Σ[yᵢ])⁻¹ = 𝒪(Σ[x'ᵢ]) 𝒪(Σ[y'ᵢ])⁻¹`. Consider the split
   divisors of degree `2d` given by the concatenations `x ++ y'`,
   `x' ++ y` and `y ++ y'`; the last is also the split divisor of
   `y' ++ y`, since the product of ideal sheaves is commutative
   (`prod_append`). By `prod_append` the hypothesis rearranges to
   `𝒪(Σ[x ++ y']) = 𝒪(Σ[x' ++ y])`, so
   `CurveHilbertLinearEquivalenceStatement` (with `Y = H₂`, `s = Ψ₂` and the
   point `y ++ y'`) gives
   `Ψ₂(Σ[x ++ y'], Σ[y ++ y']) = Ψ₂(Σ[x' ++ y], Σ[y' ++ y])`. By the sum
   property of `Ψ₂`, `prod_append₂` and `diffPoint_self`, the left side is
   `∏ φ(xᵢ, yᵢ) ∏ φ(y'ᵢ, y'ᵢ) = ∏ φ(xᵢ, yᵢ) = Ψ(Σ[xᵢ], Σ[yᵢ])` and the right
   side is `∏ φ(x'ᵢ, y'ᵢ) = Ψ(Σ[x'ᵢ], Σ[y'ᵢ])`.
3. `CurveAbelDifferenceQuotientStatement` at `d`, with `Z = B.X` (separated
   since `B` is proper), gives `f : J.X ⟶ B.X` sending the point of `J`
   classifying `𝒪(Σ[xᵢ]) 𝒪(Σ[yᵢ])⁻¹` to `Ψ(Σ[xᵢ], Σ[yᵢ])` for split
   divisors over every `T`.
4. `f` preserves the unit. Over `T₀ = C` (over `k` through `c`) take
   `x = y = (𝟙 C, …, 𝟙 C)`. The class `curvePointDifference c (𝟙 C) (𝟙 C)`
   is trivial (`curvePointDifference_val_eq_one`), so the point of `J`
   classifying it is `1` (`homEquiv_symm_toSheafify_eq_one`, using
   `IsPicardZeroMul c r`), while `Ψ(d[Δ], d[Δ]) = ∏ φ(𝟙, 𝟙) = 1`. Hence
   `c ≫ η[J.X].left ≫ f.left = c ≫ η[B.X].left`, and
   `ext_of_isDominant_of_isSeparated` (`c` dominant, `B` separated over `k`)
   gives `η[J.X] ≫ f = η[B.X]`.
5. `fieldPointedMorphismRigidity` (module
   `Langlands.AbelianScheme.FieldPointedMorphismRigidityProof`: over a
   field, a morphism from a smooth, proper, geometrically connected group
   scheme to a group scheme of finite presentation that preserves the unit
   is a homomorphism), applied to `J` and `B`, gives `IsMonHom f`, so `f` is
   a homomorphism `J ⟶ B`.
6. `F ≫ f = φ`. Over `T₁ = C ×_k C` (over `k` through the first
   projection) take `x = (P₁, P₂, …, P₂)` and `y = (P₂, …, P₂)` with `d₀`,
   respectively `d₀ + 1`, copies of the second projection `P₂`. Then
   `𝒪(Σ[xᵢ]) 𝒪(Σ[yᵢ])⁻¹ = 𝒪([P₁]) 𝒪([P₂])^{d₀} (𝒪([P₂])^{d₀+1})⁻¹`
   is `curveDiagonalDifference c`, whose point of `J` is `F`, and
   `Ψ(Σ[xᵢ], Σ[yᵢ]) = φ(P₁, P₂) ∏ φ(P₂, P₂) = φ(P₁, P₂) = φ`.

## Relation to the sources

J. S. Milne, *Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`), Proposition 6.4 (PDF
pp. 20–21) proves the factorization by extending `k` to a field where `C`
has a rational point `P`, writing `φ(a, b) = φ₁(a) + φ₂(b)` with
J. S. Milne, *Abelian varieties* (registered as
`milne-abelian-varieties-1986-author-2022`), Corollary 2.5 (PDF p. 4), and
factoring `φ₁` through `J` by Proposition 6.1 (PDF pp. 19–20), whose proof
sums over `C^g`, descends to `C^(g)` and uses that `C^(g) → J` is birational.
The reduction here works over `k` throughout: the difference sum map
replaces the sums over `C^g`, the Abel difference map for large `d` (Milne,
*Jacobian varieties*, Remark 5.6(c), PDF p. 19) replaces the birational map
`C^(g) → J`, and constancy on linear systems (`P¹` maps constantly to an
abelian variety, *Abelian varieties*, Corollary 3.8, PDF p. 5) shows that
the difference sum map is constant on its fibres. Milne assumes positive
genus in §6; the three hypotheses and the target are stated for all genera.
