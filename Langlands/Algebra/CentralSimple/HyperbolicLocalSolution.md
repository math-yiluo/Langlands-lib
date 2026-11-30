# Symmetric units of the form `x τ(x)` from hyperbolic idempotents

This module solves the equation `y = x τ(x)` for symmetric units `y` in two situations:
abstractly, when there is an idempotent exchanged with its complement by the involution
and commuting with `y` (or a conjugate of such an idempotent exchanged with its complement
by the twisted involution `a ↦ y τ(a) y⁻¹`); and for an involution of the second kind after
extending scalars to a field over which the quadratic center splits. The second case covers
the archimedean completions of a totally complex number field. It also proves that in a
ring isomorphic to the endomorphism ring of a finite-dimensional vector space, two
idempotents that are each conjugate to their complement are conjugate to each other.

Involutions are `Langlands.GroupScheme.Quaternionic.FirstKindInvolution K A`: `K`-linear,
anti-multiplicative and involutive maps of a `K`-algebra `A`. The scalar extension
`τ.baseChange k` is `id_k ⊗ τ` on `k ⊗[K] A`. For a quadratic extension `E/F`,
`conjugation F E` is its nontrivial automorphism, and `skewRoot F E` and `skewSq F E`
(from `Langlands.Algebra.CentralSimple.LandherrQuadraticData`) are a chosen nonzero
`r ∈ E` with `conjugation F E r = -r` and the element `d ∈ F` with `algebraMap F E d = r * r`.

## Statements

- `exists_eq_mul_involution_of_idempotent`. Let `σ` be an involution of the
  `K`-algebra `A`, let `y` be a unit with `σ y = y`, and let `f` be an idempotent
  (`f * f = f`) with `σ f = 1 - f` and `y * f = f * y`. Then `y = x * σ x` for some unit
  `x` of `A`.
- `exists_eq_mul_involution_of_conj_idempotent`. Let `σ` be an involution of the
  `K`-algebra `A`, `y` a unit with `σ y = y`, `f` an idempotent with `σ f = 1 - f`, `x` a
  unit and `e` an element with `x * f = e * x` (so `e = x f x⁻¹`), and suppose
  `y * σ e = (1 - e) * y`. Then `y = z * σ z` for some unit `z` of `A`.
- `exists_conj_of_finrank_eq`. Let `V` be a finite-dimensional vector space over a field
  `L`, and `p`, `q` idempotent endomorphisms of `V` whose ranges have equal `finrank` and
  whose kernels have equal `finrank`. Then there is a unit `g` of `Module.End L V` with
  `g * p = q * g`.
- `finrank_range_eq_of_conj`. For endomorphisms `p`, `p'` of a vector space `V` (not
  necessarily finite-dimensional) and a unit `a` of `Module.End L V` with `a * p = p' * a`,
  the ranges of `p'` and `p` have equal `finrank`.
- `finrank_range_eq_finrank_ker`. If `p` is an idempotent endomorphism of `V` and
  `a * p = (1 - p) * a` for a unit `a`, then the range and kernel of `p` have equal `finrank`.
- `exists_conj_of_conj_one_sub`. Let `A` be a ring with a ring isomorphism
  `Φ : A ≃+* Module.End L V`, `V` finite-dimensional. If `p`, `q` are idempotents of `A` and
  `a`, `b` units with `a * p = (1 - p) * a` and `b * q = (1 - q) * b`, then there is a unit
  `g` of `A` with `g * p = q * g`.
- `baseChange_map_toAlgHom`. Let `E/F` be a separable quadratic extension, `B` an
  `E`-algebra which is also an `F`-algebra with `IsScalarTower F E B`, and `τ` an
  involution of the `F`-algebra `B` with `τ (algebraMap E B e) = algebraMap E B (conjugation F E e)`.
  For a commutative `F`-algebra `k`, write `φ : k ⊗[F] E → k ⊗[F] B` for
  `Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom F E B)`. Then
  `τ.baseChange k (φ r) = φ (tensorConjugation F E k r)` for every `r`, where
  `tensorConjugation F E k` is `id_k ⊗ conjugation F E`.
- `map_toAlgHom_mul_comm`. With `φ` as above (no quadratic hypothesis needed),
  `φ r` commutes with `1 ⊗ b` for every `r ∈ k ⊗[F] E` and `b ∈ B`.
- `exists_eq_mul_baseChange_of_isSquare` (split places). Let `F` have characteristic
  zero, `E/F`, `B` and `τ` be as above, and let `k` be a field and an `F`-algebra such that
  `algebraMap F k (skewSq F E)` is a square in `k`. Then for every unit `y` of `B` with
  `τ y = y` there is a unit `x` of `k ⊗[F] B` with `1 ⊗ y = x * τ.baseChange k x`.
- `isSquare_algebraMap_infinitePlace_completion`. If `F` is a totally complex number
  field and `w` an infinite place of `F`, then `algebraMap F w.Completion a` is a
  square for every `a ∈ F`.
- `exists_eq_mul_baseChange_infinitePlace` (infinite places). If `F` is a totally
  complex number field, `E/F`, `B` and `τ` are as above and `y` is a `τ`-symmetric unit
  of `B`, then for each infinite place `w` of `F` there is a unit `x` of
  `w.Completion ⊗[F] B` with `1 ⊗ y = x * τ.baseChange w.Completion x`.

## Proofs

**`exists_eq_mul_involution_of_idempotent`.** Write `g = 1 - f`, so `f + g = 1`,
`f g = g f = 0` and `g g = g`. The inverse `y⁻¹` also commutes with `f` and `g`. For
elements `c`, `d` with `d f = f d` one has `(c f + g)(d f + g) = c d f + g`. Hence
`x = y f + g` is a unit with inverse `y⁻¹ f + g`. Since `σ g = f`, `σ x = g y + f`, and
`x σ(x) = (y f + g)(g y + f) = y f + g y = y (f + g) = y`.

**`exists_eq_mul_involution_of_conj_idempotent`.** The element `σ x` is a unit with inverse
`σ (x⁻¹)`. Put `y' = x⁻¹ y (σ x)⁻¹`; it is `σ`-symmetric because `σ` reverses products and
`σ y = y`. From `x f = e x` one gets `x⁻¹ e = f x⁻¹`, and applying `σ` gives
`σ(x) σ(e) = (1 - f) σ(x)`, hence `σ(x)⁻¹ (1 - f) = σ(e) σ(x)⁻¹`. Using these and the
hypothesis `y σ(e) = (1 - e) y`:
`y' (1 - f) = x⁻¹ y σ(e) σ(x)⁻¹ = x⁻¹ (1 - e) y σ(x)⁻¹ = (1 - f) y'`, so `y'` commutes
with `f`. By `exists_eq_mul_involution_of_idempotent`, `y' = w σ(w)`, and then
`y = x y' σ(x) = (x w) σ(x w)`.

**`exists_conj_of_finrank_eq`.** An idempotent `p` gives the decomposition
`V = range p ⊕ ker p` (`IsIdempotentElem.isCompl`, `Submodule.prodEquivOfIsCompl`), and
likewise for `q`. Linear isomorphisms `α : range p ≃ range q` and `β : ker p ≃ ker q` exist
by `LinearEquiv.ofFinrankEq`. The automorphism `G` of `V` which is `α ⊕ β` in these
decompositions satisfies `G p = q G`: writing `v = a + b` with `a ∈ range p` and
`b ∈ ker p`, both sides send `v` to `α a`.

**`finrank_range_eq_of_conj`.** The unit `a` is bijective, and
`range p' = range (p' a) = range (a p) = a (range p)`; the injective map `a` restricts to a
linear isomorphism `range p ≃ a (range p)` (`Submodule.equivMapOfInjective`).

**`finrank_range_eq_finrank_ker`.** For an idempotent, `ker p = range (1 - p)`
(`IsIdempotentElem.ker_eq_range_one_sub`); apply `finrank_range_eq_of_conj`.

**`exists_conj_of_conj_one_sub`.** Transport everything along `Φ`. The images `Φ p`, `Φ q`
are idempotents conjugate to their complements, so each has range and kernel of equal
`finrank`. Since range and kernel dimensions add up to `finrank L V`
(`LinearMap.finrank_range_add_finrank_ker`), the ranges of `Φ p` and `Φ q` have equal
`finrank`, and so do the kernels. `exists_conj_of_finrank_eq` gives `g` with
`g Φ(p) = Φ(q) g`, and `Φ⁻¹ g` is the required unit of `A`.

**`baseChange_map_toAlgHom` and `map_toAlgHom_mul_comm`.** Induction on tensors; on a pure
tensor `a ⊗ e` they reduce to the hypothesis on `τ` and to the centrality
`Algebra.commutes` of `algebraMap E B e` in `B`.

**`exists_eq_mul_baseChange_of_isSquare`.** Let `s ∈ k` with `s * s = d`. Then `s ≠ 0`
because `r ≠ 0`, and `2` is invertible in `k` because `k` has characteristic zero. In the
commutative ring `k ⊗[F] E` let `ω = 1 ⊗ r`, so `ω² = s²`, and let
`ε = 2⁻¹ (1 + s⁻¹ ω)`. A `linear_combination` computation gives `ε² = ε`, and since
`id ⊗ conjugation` maps `ω` to `-ω`, it maps `ε` to `1 - ε`. By the two lemmas above,
`f = φ ε` is an idempotent of `k ⊗[F] B` with `τ_k f = 1 - f` which commutes with the
symmetric unit `1 ⊗ y`. Now apply `exists_eq_mul_involution_of_idempotent` to
`τ.baseChange k`, the unit `1 ⊗ y` and `f`.

**`isSquare_algebraMap_infinitePlace_completion`.** Every infinite place of a totally
complex field is complex (`IsTotallyComplex.isComplex`), so
`InfinitePlace.Completion.ringEquivComplexOfIsComplex` identifies `w.Completion` with `ℂ`,
which is algebraically closed. A square root in `ℂ` pulls back along this ring
isomorphism.

**`exists_eq_mul_baseChange_infinitePlace`.** Combine the previous two results with
`k = w.Completion`.

## Provenance

Internal; derived. Over a field `k` in which `d` is a square, `k ⊗[F] E ≅ k × k`.
Knus, Merkurjev, Rost and Tignol, *The Book of Involutions* (1998), Proposition (2.14),
printed p. 21, shows that an algebra with involution of the second kind whose center is
`k × k` is isomorphic to `(C × C^op, ε)` with the exchange involution
`ε (a, b^op) = (b, a^op)`; there a symmetric unit `(a, a^op)` equals `x ε(x)` for
`x = (a, 1)`. The proof here does not identify `k ⊗[F] B` with such a product; it only uses
the central idempotent `ε = 2⁻¹ (1 + s⁻¹ ω)` (the unit `(1, 0)` of `k × k`) and the explicit
factorization in `exists_eq_mul_involution_of_idempotent`.

The reduction in `exists_eq_mul_involution_of_conj_idempotent` and the conjugacy of
idempotents by the dimensions of their images and kernels are standard linear algebra; they
are stated here in the form needed to treat places where the quadratic center does not
split, where the relevant hyperbolic idempotent need not commute with `y`.
