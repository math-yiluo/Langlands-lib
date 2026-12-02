# Smoothness of the Abel difference map of a curve in large degree

`Langlands.AbelianScheme.CurveAbelDifferenceSmoothStatement` says that for
large `d` the Abel difference map
`Hilb^d_{C/k} ×_k Hilb^d_{C/k} ⟶ Pic⁰_{C/k}`, `(D, E) ↦ [𝒪(D) ⊗ 𝒪(E)⁻¹]`,
of a smooth proper geometrically connected curve over a field is smooth and
surjective. The module states the proposition and does not prove it.

## Statement

The universe is `u`. For a field `k`, a scheme `C` with `c : C ⟶ Spec k`
smooth of relative dimension one, proper and geometrically connected, an
object `J` of `Over (Spec k)` and a representation
`r : (picardFunctorDegree c 0).obj.RepresentableBy J` of the degree-zero
Picard functor `Pic⁰_{C/k}` (the fppf sheafification of the functor
`picardSubfunctorDegree c 0` of classes in `Pic (C ×_k T)` of fibrewise
degree zero, from the `weil-conjectures` package), there is `d₀ : ℕ` such
that for every `d ≥ d₀`, every object `H` of `Over (Spec k)` and every
representation `e : (hilbertPresheaf c d).RepresentableBy H` of the Hilbert
functor `Hilb^d_{C/k}`, the underlying morphism of schemes of the Abel
difference map `curveAbelDifferenceMap c r e : H ⊗ H ⟶ J` (module
`Langlands.AbelianScheme.CurveAbelDifference`) is smooth and surjective.

By `lift_comp_curveAbelDifferenceMap`, the Abel difference map sends a pair
`(D, E)` of points of `Hilb^d_{C/k}(T)` to the point of `J` classifying
`𝒪(D) ⊗ 𝒪(E)⁻¹`.

## Mathematical origin

J. S. Milne, *Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`), Section 5 (PDF p. 16) works with
a complete nonsingular curve `C` of genus `g > 0` with a `k`-rational point
`P`, and the map `f^(r) : C^(r) ⟶ J`, `D ↦ [D - rP]`, from the symmetric
power `C^(r)`, which represents the functor of relative effective divisors of
degree `r` (Theorem 3.13 and Remark 3.15, PDF p. 13), so `C^(r) ≅ Hilb^r_{C/k}`.
Remark 5.6(c) (PDF p. 19) says that for `r > 2g - 2` the map `f^(r)` is smooth
and its fibres are the linear systems `|D| ≅ P^{r-g}`. For `r ≥ g` it is
surjective, because every divisor class of degree `r ≥ g` is effective
(Riemann–Roch). Equivalently, by Theorem 5.1(a) (PDF p. 16) `f^(g)` maps
`C^(g)` onto `J`, and `f^(r)(D + (r - g)P) = f^(g)(D)`.

The statement follows with `d₀ = 2g - 1` (and `d₀ = 0` in genus zero).
Smoothness and surjectivity descend along the field extension from `k` to an
algebraic closure `k̄`. The base changes of `J` and `H` to `k̄` represent the
degree-zero Picard functor and the Hilbert functor of `C_k̄`, and the base
change of the Abel difference map is the Abel difference map of `C_k̄`. So one
may assume that `k` is algebraically closed and choose a point `P`. Then the
Abel difference map is the composite of
`f^(d) × f^(d) : C^(d) ×_k C^(d) ⟶ J ×_k J` with the subtraction
`J ×_k J ⟶ J`, `(a, b) ↦ a - b`. The first map is smooth and surjective for
`d ≥ 2g - 1`. The second is the isomorphism `(a, b) ↦ (a - b, b)` followed by
the first projection `J ×_k J ⟶ J`, which is smooth and surjective because
`J` is an abelian variety (Theorem 1.1, PDF p. 2), so smooth over `k`. In
genus zero, over the algebraically closed field, `J` is `Spec k` and
`Hilb^d_{C/k}` is the projective space `P^d`, so the Abel difference map is
the structure morphism of `P^d ×_k P^d`, which is smooth and surjective.

The proposition is stated with `∃ d₀` rather than with the explicit bound
`2g - 1`.
