# The degree-zero Picard scheme of a curve as a quotient of pairs of divisors

`Langlands.AbelianScheme.CurveAbelDifferenceQuotientStatement` says that for
large `d` the Abel difference map
`Hilb^d_{C/k} ×_k Hilb^d_{C/k} ⟶ Pic⁰_{C/k}`, `(D, E) ↦ [𝒪(D) ⊗ 𝒪(E)⁻¹]`,
is a quotient map for morphisms to separated `k`-schemes: a morphism out of
`Hilb^d ×_k Hilb^d` that is constant on the geometric fibres of the Abel
difference map factors through `Pic⁰_{C/k}`. The module states the
proposition and does not prove it.

## Statement

The universe is `u`. For a field `k`, a scheme `C` with `c : C ⟶ Spec k`
smooth of relative dimension one, proper and geometrically connected, an
object `J` of `Over (Spec k)` and a representation
`r : (picardFunctorDegree c 0).obj.RepresentableBy J` of the degree-zero
Picard functor `Pic⁰_{C/k}` of the `weil-conjectures` package (the fppf
sheafification of the functor `picardSubfunctorDegree c 0` of classes in
`Pic (C ×_k T)` of fibrewise degree zero), there is `d₀ : ℕ` such that the
following holds for every `d ≥ d₀`, every object `H` of `Over (Spec k)` with
a representation `e : (hilbertPresheaf c d).RepresentableBy H` of the
Hilbert functor `Hilb^d_{C/k}`, every object `Z` of `Over (Spec k)` with
`IsSeparated Z.hom` and every morphism `Ψ : H ⊗ H ⟶ Z` in `Over (Spec k)`.

Below, for an object `T` of `Over (Spec k)` and a family
`x : Fin d → (T.left ⟶ C)` of `T`-points of `C` over `k`, a point `D` of
`Hilb^d_{C/k}(T)` is *the split divisor* `Σᵢ [xᵢ]` if its ideal sheaf is the
product over `i` of the ideal sheaves of the graphs
`curveGraphDivisor c (x i)` (module
`Langlands.AbelianScheme.CurveJacobianPair`), and `𝒪(Σᵢ [xᵢ])` denotes the
product over `i` of the classes `abelClass c (curveGraphDivisor c (x i))` in
`Pic (C ×_k T)`. Here `abelClass` (`WeilConjectures.AlgebraicGeometry.Picard.Jacobian`)
is the class of the dual of the ideal sheaf, and the product in
`Pic (C ×_k T)` is the tensor product of line bundles.

*Hypothesis* (constancy on geometric fibres). For every algebraically closed
field `K` with a `k`-algebra structure, with `T = Spec K` over `k`, all
families `x, y, x', y' : Fin d → (T.left ⟶ C)` of `K`-points of `C` and the
split divisors `D = Σ [xᵢ]`, `E = Σ [yᵢ]`, `D' = Σ [x'ᵢ]`, `E' = Σ [y'ᵢ]`
in `Hilb^d_{C/k}(T)`: if

```text
𝒪(Σ [xᵢ]) * 𝒪(Σ [yᵢ])⁻¹ = 𝒪(Σ [x'ᵢ]) * 𝒪(Σ [y'ᵢ])⁻¹   in Pic (C_K),
```

then `lift (e.homEquiv.symm D) (e.homEquiv.symm E) ≫ Ψ` equals
`lift (e.homEquiv.symm D') (e.homEquiv.symm E') ≫ Ψ`.

*Conclusion.* There is a morphism `f : J ⟶ Z` such that for every object
`T` of `Over (Spec k)`, all families `x, y : Fin d → (T.left ⟶ C)`, the split
divisors `D = Σ [xᵢ]`, `E = Σ [yᵢ]` in `Hilb^d_{C/k}(T)`, and every section
`L` of `picardSubfunctorDegree c 0` over `T` with
`L = 𝒪(Σ [xᵢ]) * 𝒪(Σ [yᵢ])⁻¹`,

```text
r.homEquiv.symm (toSheafify _ _ L) ≫ f = lift (e.homEquiv.symm D) (e.homEquiv.symm E) ≫ Ψ,
```

that is, `f` sends the point of `J` classifying `𝒪(D) ⊗ 𝒪(E)⁻¹` to
`Ψ(D, E)`.

The hypothesis and the conclusion are stated for split divisors only; over
an algebraically closed field every effective divisor on `C_K` is split.

## Mathematical origin

The statement is the quotient property behind the construction of the
Jacobian from symmetric powers, in J. S. Milne, *Jacobian varieties*
(registered as `milne-jacobian-varieties-1986-author-2021`), Remark 5.6(c)
(PDF p. 19): the fibres of the map of functors `C^(r) → J`,
`D ↦ [D - rP]`, are the linear systems `|D|`, and for `r > 2g - 2`, `g` the
genus of `C`, the map `f^(r) : C^(r) → J` is smooth with fibres the copies of
`P^{r-g}` in `C^(r)`. Milne works with a rational point `P`; the Abel
difference map needs none. One may take `d₀ = 2g - 1` (and `d₀ = 0` when
`g = 0`). It holds for the following reasons.

1. For `d ≥ d₀`, the Abel difference map `α : H ×_k H ⟶ J` (defined by the
   classes `𝒪(D) ⊗ 𝒪(E)⁻¹` of the universal divisors) is smooth and
   surjective: after extending `k` to an algebraic closure and choosing a
   point `P` of `C`, it is the composite of `f^(d) × f^(d)` with the
   subtraction `J × J → J`, both smooth and surjective (`f^(d)` is surjective
   because every divisor class of degree `d ≥ g` is effective). So `α` is an
   fppf covering.
2. `Ψ` descends along `α` to a morphism `f : J ⟶ Z` as soon as its two
   pullbacks to `R = (H ×_k H) ×_J (H ×_k H)` agree. Since `R` is smooth over
   `H ×_k H`, it is reduced and locally of finite type over `k`, and since
   `Z` is separated, two morphisms `R ⟶ Z` agree as soon as they agree at
   the points of `R` with values in algebraically closed fields `K`. Over
   such `K` every point of `Hilb^d_{C/k}(K)` is a split divisor, and two
   points of `H ×_k H` have the same image in `J(K) = Pic⁰(C_K)` exactly
   when the classes `𝒪(D) ⊗ 𝒪(E)⁻¹` agree in `Pic (C_K)`. This is the
   hypothesis.
3. For split divisors over any `T`, the ideal sheaf of `Σᵢ [xᵢ]` is the
   product of the invertible ideal sheaves of the graphs, so `𝒪(Σᵢ [xᵢ])` is
   the tensor product of the `𝒪([xᵢ])`, and `α(D, E)` is the point of `J`
   classifying `L`. Hence `f(α(D, E)) = Ψ(D, E)` is the conclusion.
