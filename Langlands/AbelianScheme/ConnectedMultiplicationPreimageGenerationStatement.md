# Curves with geometrically connected multiplication preimages generate

Module
`Langlands.AbelianScheme.ConnectedMultiplicationPreimageGenerationStatement`,
namespace `Langlands.AbelianScheme`. The module states the proposition
`ConnectedMultiplicationPreimageGenerationStatement` and does not prove it.

## Statement

The universe is `u`. Let `k` be a field in universe `u` (finite or
infinite), `A` an abelian scheme over `Spec k`, `C` a scheme in universe `u`,
`c : C ⟶ Spec k` and `i : C ⟶ A.X.left` with `hi : i ≫ A.X.hom = c`.
Assume

1. `IsSmoothProperCurve c` (module `Langlands.AbelianScheme.CurveAlbanese`);
2. for every natural number `n` with `(n : k) ≠ 0`, the morphism
   `pullback.snd (hom (multiplication A n)) i ≫ c` is geometrically connected.

Then for every abelian scheme `B` over `Spec k`, every homomorphism
`f : B ⟶ A` and every morphism of schemes `ψ : pullback c c ⟶ B.X.left` with
`ψ ≫ hom f = curveDifference A c i hi`, the morphism of schemes `hom f`
underlying `f` is surjective (Mathlib's `Surjective`).

Hypothesis 2 is condition 3 of `ConnectedMultiplicationPreimageCurveStatement`
(see `ConnectedMultiplicationPreimageCurveStatement.md`): the preimage
`[n]⁻¹(C) = A ×_{[n], A, i} C` of the curve under multiplication by `n` is
geometrically connected over `k` for every `n` prime to the characteristic.
`curveDifference A c i hi : C ×_k C ⟶ A` is the difference map
`(P₁, P₂) ↦ i(P₁) - i(P₂)` of the module
`Langlands.AbelianScheme.CurveDifference`. The conclusion says that every
homomorphism of abelian varieties into `A` through which the difference map
factors is surjective; no condition on `ψ` beyond the factorization is
imposed.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`), final step of the proof of
Theorem 10.1 (PDF pp. 34–35). There `C ⊆ A` is the nonsingular curve cut
out of `A` by general hyperplanes (see
`ConnectedMultiplicationPreimageCurveStatement.md`). Let `A₁` be the image of
the map `J → A` arising from the inclusion of `C`; it is an abelian
subvariety of `A` containing `C`. If `A₁ ≠ A`, Milne takes an abelian
subvariety `A₂` of `A` such that the addition map `A₁ × A₂ → A` is an
isogeny (Milne, *Abelian varieties*, Proposition 12.1), so that `A₁ ∩ A₂`
and hence `C ∩ A₂` are finite, and an integer `n > 1` prime to the
characteristic. He considers the finite surjective map

`π : A₁ × A₂ → A`, `(a₁, a₂) ↦ a₁ + n a₂`,

the composite of `1 × n` on `A₁ × A₂` with the addition isogeny. The
projection of `π⁻¹(C)` to `A₂` is a finite set with more than one point,
so `π⁻¹(C)` is not geometrically connected. Milne obtains the contradiction
from the connectedness of `π⁻¹(C)` that he derives from repeated
applications of his Lemma 10.3 to finite maps from nonsingular varieties
(the printed lemma needs a condition on the source, see
`ConnectedMultiplicationPreimageCurveStatement.md`); so `A₁ = A`.

The Lean statement is derived from this step in two ways.

- The homomorphism is any `f : B ⟶ A` through which the difference map
  factors, not only `J → A`. What the step uses about `J → A` is that its
  image contains the differences `i(P₁) - i(P₂)`, which holds for every such
  `f`.
- The connectedness hypothesis (hypothesis 2) concerns only the preimages
  under the maps `[n] : A → A` with `n` prime to the characteristic, in
  place of Milne's map `π`. By J. S. Milne, *Abelian varieties*, in the same
  volume, author's revision of January 2, 2022 (registered as
  `milne-abelian-varieties-1986-author-2022`), Theorem 8.2 (PDF p. 13),
  these maps are finite étale isogenies; for them the ample-divisor argument
  of Lemma 10.3 applies to the successive hyperplane sections, as explained
  in `ConnectedMultiplicationPreimageCurveStatement.md`, and this is the
  hypothesis that `ConnectedMultiplicationPreimageCurveStatement` provides.

With multiplication in place of Milne's map `A₁ × A₂ → A`, the step reads as
follows. After base change to an algebraic closure `k̄`, the image `A₁` of
`f` is an abelian subvariety of `A` (closed because `B` is proper). Choose a
point `P₀` of `C` over `k̄` (it exists because `C` is geometrically
connected, hence nonempty) and put `a = i(P₀)`. Since
`i(P) - a = f(ψ(P, P₀))`, the image of `C` lies in the coset `a + A₁`. If
`A₁ ≠ A`, then `dim A₁ < dim A`; take an integer `n > 1` prime to the
characteristic. By Theorem 8.2 of *Abelian varieties* the group `A[n](k̄)`
has `n^{2 dim A}` elements and `A₁[n](k̄)` has `n^{2 dim A₁}`, so some `h` in
`A[n](k̄)` is not in `A₁`. Choose `x₀` with `n x₀ = a`. The preimage
`[n]⁻¹(a + A₁)` is the union of the finitely many cosets `x₀ + t + A₁` with
`t` in `A[n]`; distinct cosets are disjoint and closed, so each of them is
open and closed in `[n]⁻¹(a + A₁)`. The projection of `[n]⁻¹(C)` to `A`
lands in `[n]⁻¹(a + A₁)` and meets the two different cosets `x₀ + A₁` and
`x₀ + h + A₁`, at the points `(x₀, P₀)` and `(x₀ + h, P₀)`. So `[n]⁻¹(C)` is not connected over `k̄`,
contradicting hypothesis 2. Hence `A₁ = A`, and `hom f` is surjective.

Hypothesis 1 is stronger than this argument needs (it uses only that `C` is
nonempty over `k̄`); it is kept because it is the setting of the source and
of `ConnectedMultiplicationPreimageCurveStatement`.
