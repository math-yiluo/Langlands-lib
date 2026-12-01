# Difference sum maps on Hilbert schemes of points of a curve

`Langlands.AbelianScheme.CurveHilbertDifferenceSumStatement` says that a
`k`-morphism `φ : C ×_k C ⟶ B` from the square of a curve to an abelian
variety induces a morphism `Hilb^d_{C/k} ×_k Hilb^d_{C/k} ⟶ B` sending a
pair of split divisors `(Σᵢ [xᵢ], Σᵢ [yᵢ])` to `Σᵢ φ(xᵢ, yᵢ)`. The module
states the proposition and does not prove it.

## Statement

The universe is `u`. For

- a field `k`;
- a scheme `C` with `c : C ⟶ Spec k` smooth of relative dimension one,
  proper and geometrically connected (the instances
  `SmoothOfRelativeDimension 1 c`, `IsProper c`, `GeometricallyConnected c`);
- an abelian scheme `B` over `Spec k` and a morphism
  `φ : pullback c c ⟶ B.X.left` with `φ ≫ B.X.hom = pullback.fst c c ≫ c`
  (a morphism over `k`, with `C ×_k C` over `k` through the first
  projection);
- a natural number `d`, an object `H` of `Over (Spec k)` and a
  representation `e : (hilbertPresheaf c d).RepresentableBy H` of the
  Hilbert functor `Hilb^d_{C/k}` of the `weil-conjectures` package (closed
  subschemes of `C ×_k T` finite locally free of degree `d` over `T`, given
  by their ideal sheaves),

there is a morphism `Ψ : H ⊗ H ⟶ B.X` in `Over (Spec k)` with the following
property. Let `T` be an object of `Over (Spec k)`, let
`x, y : Fin d → (T.left ⟶ C)` be families of `T`-points of `C` over `k`, and
let `D, E` be points of `Hilb^d_{C/k}(T)` whose ideal sheaves are the
products over `i` of the ideal sheaves of the graphs `curveGraphDivisor c (x i)`,
respectively `curveGraphDivisor c (y i)` (module
`Langlands.AbelianScheme.CurveJacobianPair`). Then

```text
lift (e.homEquiv.symm D) (e.homEquiv.symm E) ≫ Ψ = ∏ i, φ ∘ (x i, y i)
```

where `φ ∘ (x i, y i)` is the `T`-point
`Over.homMk (pullback.lift (x i) (y i) _ ≫ φ) _` of `B.X` and the product is
taken in the commutative group `T ⟶ B.X` of `T`-points of `B` (the group law
of `B`, written multiplicatively).

The divisors `D` and `E` are the split divisors `Σᵢ [xᵢ]` and `Σᵢ [yᵢ]`;
only the values of `Ψ` at pairs of split divisors are prescribed.

## Mathematical origin

The statement is the construction of the map `C^(g) → A`,
`(P₁, …, P_g) ↦ Σᵢ φ(Pᵢ)`, in the proof of Proposition 6.1 of J. S. Milne,
*Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`, PDF pp. 19–20), carried out for
a morphism of two variables and for the Hilbert scheme in place of the
symmetric power. It holds for the following reasons.

1. The morphism `C^d ×_k C^d ⟶ B`, `(x, y) ↦ Σᵢ φ(xᵢ, yᵢ)`, is invariant
   under `S_d × S_d` acting separately on the two factors. This is an
   equality of morphisms from the geometrically reduced `k`-scheme
   `C^{2d}` to the separated `B`, so it may be checked after extending `k`
   to an algebraic closure `k̄`. There `C` has a rational point `P`, and
   J. S. Milne, *Abelian varieties* (registered as
   `milne-abelian-varieties-1986-author-2022`), Corollary 2.5 (PDF p. 4),
   applied to `φ - φ(P, P)`, writes `φ(a, b) = φ₁(a) + φ₂(b) + φ(P, P)`.
   Hence `Σᵢ φ(xᵢ, yᵢ) = Σᵢ φ₁(xᵢ) + Σᵢ φ₂(yᵢ) + d φ(P, P)`, which is
   symmetric in the `xᵢ` and in the `yᵢ` separately.
2. By Milne, *Jacobian varieties*, Proposition 3.1 (PDF p. 9), applied to
   each factor (invariants commute with tensor products over a field),
   `C^(d) ×_k C^(d)` is the quotient of `C^d ×_k C^d` by `S_d × S_d`, so the
   morphism factors through `C^(d) ×_k C^(d)`.
3. By Theorem 3.13 and Remark 3.15 (PDF p. 13), `C^(d)` represents the
   functor of relative effective divisors of degree `d`, which is
   `Hilb^d_{C/k}`, and the proof of Theorem 3.13 shows that the split
   divisor `Σᵢ [xᵢ]` corresponds to the composite `T ⟶ C^d ⟶ C^(d)`. The
   composite `H ×_k H ≅ C^(d) ×_k C^(d) ⟶ B` is the required `Ψ`.

For `d = 0` both sides are trivial: `Hilb^0_{C/k}` is `Spec k` and `Ψ` is the
unit section.
