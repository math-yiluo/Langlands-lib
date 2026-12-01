# Morphisms from Hilbert schemes of a curve to abelian varieties are constant on linear systems

`Langlands.AbelianScheme.CurveHilbertLinearEquivalenceStatement` says that a
morphism `s : Hilb^d_{C/k} ×_k Y ⟶ B` to an abelian variety takes the same
value at two linearly equivalent split divisors over an algebraically closed
field. The module states the proposition and does not prove it.

## Statement

The universe is `u`. For

- a field `k`;
- a scheme `C` with `c : C ⟶ Spec k` smooth of relative dimension one,
  proper and geometrically connected;
- a natural number `d`, an object `H` of `Over (Spec k)` and a
  representation `e : (hilbertPresheaf c d).RepresentableBy H` of the
  Hilbert functor `Hilb^d_{C/k}` of the `weil-conjectures` package;
- an abelian scheme `B` over `Spec k`, an object `Y` of `Over (Spec k)` and a
  morphism `s : H ⊗ Y ⟶ B.X` in `Over (Spec k)`;
- an algebraically closed field `K` with a `k`-algebra structure and
  `T = Over.mk (Spec.map (algebraMap k K))`, that is `Spec K` over `k`;
- families `x, x' : Fin d → (T.left ⟶ C)` of `K`-points of `C` over `k`,
  points `D, D'` of `Hilb^d_{C/k}(T)` whose ideal sheaves are the products
  over `i` of the ideal sheaves of the graphs `curveGraphDivisor c (x i)`,
  respectively `curveGraphDivisor c (x' i)` (module
  `Langlands.AbelianScheme.CurveJacobianPair`), and a morphism `y : T ⟶ Y`,

if the products over `i` of the classes `abelClass c (curveGraphDivisor c (x i))`
and `abelClass c (curveGraphDivisor c (x' i))` in `Pic (C ×_k T)` are equal,
then

```text
lift (e.homEquiv.symm D) y ≫ s = lift (e.homEquiv.symm D') y ≫ s.
```

Here `abelClass` (`WeilConjectures.AlgebraicGeometry.Picard.Jacobian` in the
`weil-conjectures` package) is the class `𝒪(D)` of a point `D` of the Hilbert
functor, the dual of its ideal sheaf, and the product in `Pic (C ×_k T)` is
the tensor product of line bundles. So `D = Σᵢ [xᵢ]` and `D' = Σᵢ [x'ᵢ]` are
split effective divisors of degree `d` on `C_K`, the hypothesis says that
`𝒪([x₁]) ⊗ ⋯ ⊗ 𝒪([x_d]) ≅ 𝒪([x'₁]) ⊗ ⋯ ⊗ 𝒪([x'_d])`, that is `D` and `D'` are
linearly equivalent, and the conclusion says `s(D, y) = s(D', y)`.

## Mathematical origin

The statement is the observation of J. S. Milne, *Jacobian varieties*
(registered as `milne-jacobian-varieties-1986-author-2021`), Remark 5.6(c)
(PDF p. 19), that every copy of projective space in `C^(r)` is contained in
a fibre of `C^(r) → J`, used here in the direction needed to factor
morphisms through the Jacobian. It holds for the following reasons.

If `D = D'` there is nothing to prove. Otherwise choose sections `σ, σ'` of
the line bundle `𝒪(D) ≅ 𝒪(D')` on `C_K` with divisors `D` and `D'`; they are
linearly independent. The zero loci of `λσ + μσ'`, `(λ : μ) ∈ P¹_K`, form a
relative effective divisor of degree `d` on `C × P¹_K` over `P¹_K`, the
pencil spanned by `D` and `D'` in the linear system `|D|` (Milne,
*Jacobian varieties*, Exercise 3.14, PDF p. 13: `|D|` is a projective space
`P(Γ(C, 𝒪(D)))` inside `C^(d) = Hilb^d_{C/k}`). It is a morphism
`P¹_K ⟶ H` over `k` passing through `D` and `D'`. Paired with the constant
point `y`, it gives a morphism `P¹_K ⟶ H ×_k Y`, whose composite with `s` is
a `K`-morphism `P¹_K ⟶ B_K`. By J. S. Milne, *Abelian varieties* (registered
as `milne-abelian-varieties-1986-author-2022`), Corollary 3.8 (PDF p. 5),
every morphism from `P¹` to an abelian variety is constant, so
`s(D, y) = s(D', y)`.
