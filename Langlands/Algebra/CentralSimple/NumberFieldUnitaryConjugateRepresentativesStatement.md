# Rational representatives of everywhere locally unitarily conjugate similitudes

Module: `Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesStatement`.

`Langlands.CentralSimple.NumberFieldUnitaryConjugateRepresentativesStatement.{u}` is a
proposition; this module states it and does not prove it.

## The statement

It quantifies over types `F E B : Type u` with:

- `F` a number field and `E` a field with `Algebra F E`, `Algebra.IsQuadraticExtension F E`
  and `Algebra.IsSeparable F E`;
- `B` a division ring with `Algebra E B`, `Algebra F B`, `IsScalarTower F E B`,
  `FiniteDimensional E B` and `Algebra.IsCentral E B`, that is, a finite-dimensional central
  division algebra over `E` that is an `F`-algebra through `E`;
- an `F`-linear involution `τ : Quaternionic.FirstKindInvolution F B` that acts on `E` by the
  nontrivial automorphism: `τ (algebraMap E B e) = algebraMap E B (SU3Root.conjugation F E e)`
  for every `e : E`. This is an involution of the second kind.

These are the data of `Langlands.CentralSimple.NumberFieldLandherrStatement`, with `B` a
division algebra.

Write `K_v = Global.placeCompletion F v` for a place `v : Global.Place F`, archimedean or
finite, and `τ_v = τ.baseChange K_v` for the involution of `K_v ⊗[F] B`. A unit `g` is a
*similitude with multiplier `c`* if `τ(g) g = c`, and a *unitary point* if `g τ(g) = 1`; the
unitary points of `K_v ⊗[F] B` form the subgroup `UnitaryPoints.unitaryPoints τ K_v`.

The statement takes a unit `γ : Bˣ` and `c : F` with `τ γ * γ = c`, and a family `δ` with
`δ v` a unit of `K_v ⊗[F] B` for every place `v`. It assumes:

1. every `δ v` is a similitude with multiplier `c`: `τ_v (δ v) * δ v = c`;
2. at every place, `δ v = x⁻¹ (1 ⊗ γ) x` for some unit `x` of `K_v ⊗[F] B`;
3. for all but finitely many finite places `w` (`∀ᶠ w in Filter.cofinite`), `δ w = u⁻¹ (1 ⊗ γ) u`
   for some unitary point `u` of `K_w ⊗[F] B`.

The conclusion is that there is a unit `d : Bˣ` such that `γ' = d⁻¹ γ d` is a similitude with
multiplier `c` and, at every place `v`, `δ v = u⁻¹ (1 ⊗ γ') u` for some unitary point `u` of
`K_v ⊗[F] B`.

So a family of local similitudes, conjugate to `γ` everywhere and unitarily conjugate to `γ`
almost everywhere, is the family of local unitary conjugacy classes of a rational similitude.
No obstruction hypothesis is needed (see the origin below).

## Reading the hypotheses

Let `C = Z_B(γ)` be the centralizer of `γ`. It is a division algebra, and `τ` preserves it,
because `τ(γ) = c γ⁻¹`.

*Derived*: the Gram parameter. Let `δ = x⁻¹ γ x` be a similitude with multiplier `c`, `x` a
unit of `K_v ⊗[F] B`. Put `m = x τ(x)`. Then `τ(δ) δ = c` and `τ(γ) = c γ⁻¹` give
`γ⁻¹ m γ = m`, so `m` is a `τ`-symmetric unit of `K_v ⊗[F] C`. For two such
`δ = x⁻¹ γ x` and `δ' = x'⁻¹ γ x'`, with parameters `m` and `m'`:

- if `δ' = u⁻¹ δ u` with `u` unitary, then `z = x' u⁻¹ x⁻¹` centralizes `γ` and
  `m' = z m τ(z)`;
- if `m' = z m τ(z)` with `z` a unit of `K_v ⊗[F] C`, then `u = x⁻¹ z⁻¹ x'` is unitary and
  `δ' = u⁻¹ δ u`.

So the unitary conjugacy classes in hypothesis 2 correspond to the classes of the parameters
`m` under `m ↦ z m τ(z)`, `z ∈ (K_v ⊗[F] C)ˣ`. Hypothesis 3 says that almost all `m_v` are in
the class of `1`. The conclusion asks for a unit `d` of `B` with `d τ(d)` in the class of `m_v`
at every place.

*Derived*: together with hypothesis 1, hypothesis 2 says that `δ v` and `1 ⊗ γ` are conjugate
under the unitary group over an algebraic closure `F̄_v`, that is, stably conjugate. Over `F̄_v`, the algebra
`F̄_v ⊗[F] C` is a product `C₁ × C₁^op` whose two factors `τ` exchanges. Every symmetric unit is
then of the form `z τ(z)`, and replacing `x` by `z⁻¹ x` makes the conjugator unitary.

## Origin

Kottwitz (1986, §4.1, p. 378) puts the conjugacy classes in the stable conjugacy class of a
semisimple `γ₀ ∈ G(F)` with connected centralizer `I` in bijection with
`ker[H¹(F, I) → H¹(F, G)]`. The obstruction construction in §6.1 (p. 381) takes
a connected reductive group with simply connected derived group and no \(E_8\)
factors in that derived group. It starts with a semisimple reference element
`γ₀ ∈ G₀(F)` of the quasi-split inner form, an inner twisting `ψ` to `G`, and
an adelic point geometrically conjugate to `ψ(γ₀)`. The obstruction in the
dual of `𝔎(I₀/F)` governs rational realization of the adelic conjugacy class.
Kottwitz (1992, §4, p. 660) adapts this construction to use a reference
element already in `G(ℚ)`. His Lemma 2 (§2, p. 658) proves triviality of
`𝔎(I₀/ℚ)` for the division-algebra unitary similitude groups by passing to
an elliptic maximal torus containing the reference element.

This module states the existence assertion for the unitary group `U = U(B, τ)` over `F`
acting by conjugation on the similitudes of the fixed multiplier `c`. *Derived* (sketch): the
obstruction vanishes here as well. Let `L = E[γ]` be the centre of `C` and `L₀` the fixed field
of `τ` on `L`, so that `L = L₀ ⊗[F] E`. The obstruction is the product, over the places `w` of
`L₀`, of the quadratic character of `L_w / L₀_w` evaluated at the reduced norm of the parameter
`m_w` of the previous section. Because `m_v = x_v τ(x_v)` with `x_v` a unit of `K_v ⊗[F] B`,
the norm from `L₀` to `F` of that reduced norm is a norm from `E ⊗[F] K_v`. The quadratic
character of `L/L₀` is the character of `E/F` composed with the norm from `L₀` to `F`. So the
factors of the places `w` above each place `v` of `F` multiply to `1`, and the product is `1`.

The conclusion is stated with unitary conjugators, and the hypotheses ask for conjugacy by
arbitrary units together with the multiplier. A unitary conjugator lies in every group of
similitudes containing `U`. For instance, it lies in the group of similitudes whose
multiplier lies in a subfield of `F`, when `c` lies in that subfield. So the conclusion also
gives conjugacy in those groups.

## Form of the statement

The statement uses conjugacy by units of `K_v ⊗[F] B` and by unitary points, and not Galois
cohomology, because these are the notions available for central simple algebras over number
fields in the Library (`Langlands.CentralSimple.NumberFieldLandherrStatement` and
`Langlands.CentralSimple.UnitaryPoints`). The local fields are the actual completions at all
places, archimedean and finite.

## Sources

- R. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986),
  365–399: §4.1, p. 378 (conjugacy classes in a stable class and
  `ker[H¹(F, I) → H¹(F, G)]`), §6, p. 381 (the obstruction in the dual of `𝔎(I₀/F)`).
- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
  Invent. Math. 108 (1992), 653–665: §2, Lemma 2, p. 658 (`𝔎(I₀/ℚ)` is trivial).
