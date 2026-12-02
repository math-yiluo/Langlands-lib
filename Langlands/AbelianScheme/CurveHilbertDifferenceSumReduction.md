# Difference sum maps from the descent of symmetric families

The module `Langlands/AbelianScheme/CurveHilbertDifferenceSumReduction.lean`
proves the implication

```text
CurveHilbertSymmetricDescentStatement.{u} → CurveHilbertDifferenceSumStatement.{u}
```

as the theorem
`Langlands.AbelianScheme.curveHilbertDifferenceSum_of_symmetricDescent`.
It depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only.

Here, for a smooth proper geometrically connected curve `c : C ⟶ Spec k`:

- `CurveHilbertDifferenceSumStatement`
  (`Langlands/AbelianScheme/CurveHilbertDifferenceSumStatement.lean`) says
  that a `k`-morphism `φ : C ×_k C ⟶ B` to an abelian variety induces, for
  every scheme `H` representing `Hilb^d_{C/k}`, a morphism
  `Ψ : H ×_k H ⟶ B` with `Ψ(Σᵢ [xᵢ], Σᵢ [yᵢ]) = Σᵢ φ(xᵢ, yᵢ)` on split
  divisors (the group law of `B(T)` is written multiplicatively in Lean);
- `CurveHilbertSymmetricDescentStatement`
  (`Langlands/AbelianScheme/CurveHilbertSymmetricDescentStatement.lean`)
  says that a family `G T x s : T ⟶ Z` of `T`-points of a separated
  `k`-scheme `Z`, indexed by `d`-tuples `x` of `T`-points of `C` and
  `T`-points `s` of a `k`-scheme `S`, natural in `T` and invariant under
  permutations of `x`, comes from a unique morphism `H ×_k S ⟶ Z` evaluated
  at `(Σᵢ [xᵢ], s)`. It is the universal property of the symmetric power
  `C^(d) = C^d / S_d = Hilb^d_{C/k}` (J. S. Milne, *Jacobian varieties*,
  Proposition 3.1, Theorem 3.13 and Remark 3.15) with a parameter scheme
  `S`.

## Declarations

In the namespace `Langlands.AbelianScheme.CurveHilbertDifferenceSum`, for
`c : C ⟶ Spec k` and the fibre power `C^d = fiberPower c d` of the
`weil-conjectures` package (`WeilConjectures/AlgebraicGeometry/Hilbert/CurvePower.lean`,
`fiberPower c (d + 1) = C^d ×_k C`):

- `fiberPowerCoord p i`: the `i`-th coordinate `T.left ⟶ C` of a `T`-point
  `p : T ⟶ C^d`, defined by recursion on `d` with `Fin.snoc`;
  `fiberPowerCoord_castSucc`, `fiberPowerCoord_last` compute it,
  `fiberPowerCoord_comp` says it is a `T`-point over `k`, and
  `fiberPowerCoord_precomp` says it is natural in `T`;
- `fiberPower_hom_ext`: `T`-points of `C^d` with the same coordinates are
  equal;
- `fiberPowerTuple x hx`: the `T`-point of `C^d` with coordinates
  `x₁, …, x_d`; `fiberPowerTuple_fst`, `fiberPowerTuple_snd`,
  `fiberPowerCoord_tuple` (its coordinates are the `xᵢ`) and
  `comp_fiberPowerTuple` (naturality in `T`);
- `fiberPowerPerm σ`: the endomorphism
  `(p₁, …, p_d) ↦ (p_{σ 1}, …, p_{σ d})` of `C^d`, and
  `fiberPowerCoord_perm`;
- `prod_perm_right`, `prod_perm_left`: in a commutative group, if
  `F a b · F a' b' = F a b' · F a' b` for all `a, a', b, b'`, then
  `∏ᵢ F(xᵢ, yᵢ)` is unchanged when the `yᵢ`, or the `xᵢ`, are permuted.
  For `d ≥ 1` the hypothesis gives
  `F(a, b) = F(a, y₁) · F(x₁, b) / F(x₁, y₁)`, which splits the product into
  factors depending on one family only;
- `comp_diffPoint`, `diffPoint_congr`: naturality in `T` of the `T`-points
  `φ ∘ (a, b)` of `B`, which are
  `Langlands.AbelianScheme.CurveJacobianFactorization.diffPoint`
  (`Langlands/AbelianScheme/CurveJacobianFactorizationReduction.lean`),
  and their dependence on `a, b` only;
- `comp_prod`: precomposition with `T' ⟶ T` commutes with finite products
  in `B(T)`;
- `diffPoint_mul_diffPoint`: for `c` smooth of relative dimension one,
  proper and geometrically connected, and `T`-points `a, a', b, b'` of `C`,

  ```text
  φ(a, b) · φ(a', b') = φ(a, b') · φ(a', b)   in B(T);
  ```

- `prod_diffPoint_perm_right`, `prod_diffPoint_perm_left`: hence
  `∏ᵢ φ(xᵢ, yᵢ)` is unchanged when the `yᵢ`, or the `xᵢ`, are permuted.

In the namespace `Langlands.AbelianScheme`:

- `curveHilbertDifferenceSum_of_symmetricDescent`: the implication above.

## Proof of the identity `φ(a, b) · φ(a', b') = φ(a, b') · φ(a', b)`

Over an algebraically closed field with a rational point `P`, the identity
follows from J. S. Milne, *Abelian varieties*, Corollary 2.5, which writes
`φ(a, b) = φ₁(a) + φ₂(b) + φ(P, P)`. The module proves it over `k` directly
with the rigidity theorem (Milne, *Abelian varieties*, Theorem 2.1, in a
scheme-theoretic form). Let `Y = C ×_k C` with points `(a, a')` and consider over
`W = C ×_k Y` (points `(b, (a, a'))`) the morphism

```text
g(b, (a, a')) = φ(a, b) / φ(a', b) : C ×_k Y ⟶ B.
```

The rigidity lemma `AlgebraicGeometry.exists_eq_snd_comp` of the
`weil-conjectures` package
(`WeilConjectures/AlgebraicGeometry/AbelianVariety/Rigidity.lean`) applies:
`C` is proper and geometrically connected over `k`, and geometrically
reduced because it is smooth (`Smooth.geometricallyReduced`); `Y` is
connected (Mathlib's instance for a pullback along a geometrically connected
universally open morphism, with `C` connected by
`GeometricallyConnected.connectedSpace_of_subsingleton`); `B` is separated
since it is proper. For the fibre over a point `y₀` of the diagonal of `Y`:
every point of `C ×_k Y` over `y₀` lies in the image of
`q : (C ×_k Y) ×_Y C ⟶ C ×_k Y` (base change of the diagonal,
`Scheme.Pullback.range_fst`), and `q ≫ g` is the unit `T`-point of `B`
because the two coordinates `a, a'` agree after `q`. So the fibre is mapped
into the image of the unit section `Spec k ⟶ B`, a single point. The
rigidity lemma gives `h : Y ⟶ B` with `g = pr₂ ≫ h`.

For `T`-points `a, a', b, b'`, the `T`-points `(b, (a, a'))` and
`(b', (a, a'))` of `C ×_k Y` have the same image in `Y`, so
`φ(a, b) / φ(a', b) = φ(a, b') / φ(a', b')`, which is the identity.

## Proof of the implication

Let `H` represent `Hilb^d_{C/k}`.

1. Apply `CurveHilbertSymmetricDescentStatement` with `S = C^d`, `Z = B`
   and `G(T, y, s) = ∏ᵢ φ(sᵢ, yᵢ)`, where `sᵢ = fiberPowerCoord s i`.
   Naturality follows from `comp_prod`, `comp_diffPoint` and
   `fiberPowerCoord_precomp`; invariance under permutations of `y` is
   `prod_diffPoint_perm_right`. This gives `Ψ₁ : H ×_k C^d ⟶ B` with
   `Ψ₁(Σᵢ [yᵢ], s) = ∏ᵢ φ(sᵢ, yᵢ)`.
2. By the uniqueness part of step 1,
   `(H ◁ fiberPowerPerm σ) ≫ Ψ₁ = Ψ₁` for every permutation `σ`: both
   morphisms satisfy the defining property of `Ψ₁`, by
   `fiberPowerCoord_perm` and `prod_diffPoint_perm_left`.
3. Apply `CurveHilbertSymmetricDescentStatement` with `S = H`, `Z = B` and
   `G(T, x, t) = Ψ₁(t, fiberPowerTuple x)`. Naturality follows from
   `comp_fiberPowerTuple`; invariance under permutations of `x` from
   `fiberPowerTuple (x ∘ σ) = fiberPowerTuple x ≫ fiberPowerPerm σ`
   (by `fiberPower_hom_ext`) and step 2. This gives
   `Ψ : H ×_k H ⟶ B` with `Ψ(Σᵢ [xᵢ], t) = Ψ₁(t, (x₁, …, x_d))`.
4. For split divisors `D = Σᵢ [xᵢ]` and `E = Σᵢ [yᵢ]`,
   `Ψ(D, E) = Ψ₁(E, (x₁, …, x_d)) = ∏ᵢ φ(xᵢ, yᵢ)` by
   `fiberPowerCoord_tuple`, which is the claim of
   `CurveHilbertDifferenceSumStatement`.
