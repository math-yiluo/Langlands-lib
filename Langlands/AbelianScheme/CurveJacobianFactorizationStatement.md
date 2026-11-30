# Maps from `C ×_k C` vanishing on the diagonal factor through the Jacobian

Module `Langlands.AbelianScheme.CurveJacobianFactorizationStatement`,
namespace `Langlands.AbelianScheme`. The module states the proposition
`CurveJacobianFactorizationStatement` and does not prove it.

## Statement

The universe is `u`. Fix the following data:

- a field `k` in universe `u` and a scheme `C` in universe `u`;
- a morphism `c : C ⟶ Spec k` that is smooth of relative dimension one,
  proper and geometrically connected, given as instance arguments;
- an abelian scheme `J` over `Spec k` and a morphism
  `F : pullback c c ⟶ J.X.left` with `IsCurveJacobianPair c J F`.

Let `B` be an abelian scheme over `Spec k` and `φ : pullback c c ⟶ B.X.left`
a morphism with two properties:

- `φ ≫ B.X.hom = pullback.fst c c ≫ c`: `φ` is a morphism over `k`, with
  `C ×_k C` over `k` through the first projection;
- `pullback.diagonal c ≫ φ = c ≫ η[B.X].left`: `φ` vanishes on the
  diagonal, that is the diagonal `C ⟶ C ×_k C` followed by `φ` is the
  structure morphism of `C` followed by the unit section of `B`.

Then there is a homomorphism `f : J ⟶ B` with `F ≫ hom f = φ`.

`IsCurveJacobianPair c J F` is defined in
`Langlands/AbelianScheme/CurveJacobianPair.lean` (see `CurveJacobianPair.md`).
It says that `J` represents the degree-zero Picard functor `Pic⁰_{C/k}`, with
the tensor product of line bundles as group law, and that `F` classifies the
family of divisor classes `[P₁] - [P₂]` on `C` over `C ×_k C`. The two
conditions on `φ` are those of `IsAlbanese` in
`Langlands/AbelianScheme/CurveAlbanese.lean`.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`), Proposition 6.4 (PDF p. 20):
for an abelian variety `A` over `k` and a map `φ : C × C → A` with
`φ(Δ) = 0`, there is a unique homomorphism `ψ : J → A` with `ψ ∘ F = φ`.
Remark 6.5 (PDF p. 21) calls `(J, F)` the Albanese variety of `C`. The
proposition here is the existence half; the uniqueness half is
`CurveJacobianHomExtStatement`. `CurveJacobianPair.md` explains how
`IsCurveJacobianPair` expresses Milne's `J` (Theorem 1.1, PDF p. 2) and `F`
(§6, PDF p. 20).

Milne's proof for genus `g > 0` (PDF pp. 20–21) has three steps:

1. Over a finite Galois extension `k'` of `k` the curve has a rational point
   `P`. The homomorphism found over `k'` is unique, hence fixed by the Galois
   group, hence defined over `k`.
2. With a rational point `P`, J. S. Milne, *Abelian varieties*, in the same
   volume, author's revision of January 2, 2022 (registered as
   `milne-abelian-varieties-1986-author-2022`), Corollary 2.5 (PDF p. 4)
   writes `φ(a, b) = φ₁(a) + φ₂(b)` with `φ₁(P) = 0 = φ₂(P)`. Vanishing on
   the diagonal gives `φ₁ = -φ₂`.
3. Proposition 6.1 (PDF pp. 19–20) gives a homomorphism `ψ` with
   `φ₁ = ψ ∘ f^P`; then `ψ ∘ F = φ`. Its proof sums `φ₁` over `C^g`, which
   factors through the symmetric power `C^(g)`, and uses that
   `C^(g) → J` is birational (Theorem 5.1) and that rational maps into
   abelian varieties extend (*Abelian varieties*, Theorem 3.1, PDF p. 4).

For genus zero, `J = 0` (§2, PDF p. 6) and the proposition says that `φ` is
zero. That follows from *Abelian varieties*, Corollary 3.9 (PDF p. 6), as
in `CurveAlbaneseExistenceStatement.md`: over an algebraic closure
`C ×_k C` is rational, so `φ` is constant, and it vanishes on the
diagonal.
