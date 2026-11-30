# Homomorphisms out of the Jacobian of a curve are determined by `[P₁] - [P₂]`

Module `Langlands.AbelianScheme.CurveJacobianHomExtStatement`, namespace
`Langlands.AbelianScheme`. The module states the proposition
`CurveJacobianHomExtStatement` and does not prove it.

## Statement

The universe is `u`. Fix the following data:

- a field `k` in universe `u` and a scheme `C` in universe `u`;
- a morphism `c : C ⟶ Spec k` that is smooth of relative dimension one,
  proper and geometrically connected, given as instance arguments;
- an abelian scheme `J` over `Spec k` and a morphism
  `F : pullback c c ⟶ J.X.left` with `IsCurveJacobianPair c J F`.

Then for every abelian scheme `B` over `Spec k` and all homomorphisms
`f g : J ⟶ B` with `F ≫ hom f = F ≫ hom g`, we have `f = g`.

`IsCurveJacobianPair c J F` is defined in
`Langlands/AbelianScheme/CurveJacobianPair.lean` (see `CurveJacobianPair.md`).
It says that `J` represents the degree-zero Picard functor `Pic⁰_{C/k}`, with
the tensor product of line bundles as group law, and that `F` classifies the
family of divisor classes `[P₁] - [P₂]` on `C` over `C ×_k C`. In words: the
image of `F` generates `J`, so a homomorphism out of the Jacobian is
determined by its composite with `F`.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`), Proposition 6.4 (PDF p. 20):
for an abelian variety `A` over `k` and a map `φ : C × C → A` with
`φ(Δ) = 0`, there is a *unique* homomorphism `ψ : J → A` with `ψ ∘ F = φ`.
Remark 6.5 (PDF p. 21) says that this universal property characterizes
`(J, F)`. The proposition here is the uniqueness half: two homomorphisms
with the same composite with `F` are equal. The existence half is
`CurveJacobianFactorizationStatement`. Milne's `J` is the Jacobian of
Theorem 1.1 (PDF p. 2) and his `F` is `(P₁, P₂) ↦ f^P(P₁) - f^P(P₂)` (§6,
PDF p. 20); `CurveJacobianPair.md` explains how `IsCurveJacobianPair`
expresses both. Milne assumes genus `g > 0` in §6. For genus zero, `J = 0`
(§2, PDF p. 6), and the statement holds because `J ⟶ B` has only the zero
homomorphism.

Milne proves uniqueness in Proposition 6.1 (PDF pp. 19–20) for a curve with
a `k`-rational point `P`. Homomorphisms `J → A` that agree on
`f^P(C) + ⋯ + f^P(C)` (`g` summands) agree, because this sum is all of `J`.
Since `f^P(Q) = F(Q, P)`, homomorphisms that agree after composing with `F`
agree on `f^P(C)`. The proof of Proposition 6.4 (PDF p. 20) reduces the
general case to that of a rational point by a finite Galois extension of
`k`.
