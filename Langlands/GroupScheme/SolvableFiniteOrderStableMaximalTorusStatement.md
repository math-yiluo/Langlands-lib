# Statement: a finite-order automorphism of a connected solvable group stabilizes a maximal torus

`Langlands.GroupScheme.SolvableFiniteOrderStableMaximalTorusStatement.{u} : Prop` is a
statement-only, `Prop`-valued definition. This module does not prove it, and it adds no other
definitions, theorems or axioms. It imports [`Absolute.Borel`](Absolute/Borel.md), which
provides the predicate `IsSolvableGroupScheme` and, through its imports, the predicate
`IsMaximalTorus` of [`Torus.Maximal`](Torus/Maximal.md), the structure `CommGroupScheme` and
its homomorphisms with `CommGroupScheme.groupHom`.

## Lean statement

```lean
def SolvableFiniteOrderStableMaximalTorusStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (H : GroupScheme (Spec (CommRingCat.of K))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [ConnectedSpace H.X.left], IsSolvableGroupScheme H →
    ∀ (α : Aut H) (m : ℕ), 0 < m → α ^ m = 1 →
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (j : T.toGrp ⟶ H) (β : T ⟶ T),
        IsMaximalTorus j ∧ CommGroupScheme.groupHom β ≫ j = j ≫ α.asIso.hom
```

## Objects and predicates used

- **Group schemes.** `GroupScheme S` is `Grp (Over S)`. For `H : GroupScheme S`, `H.X` is its
  scheme over `S`; `H.X.left` is the underlying scheme and `H.X.hom` its structure morphism.
- `Smooth`, `IsAffineHom`, `ConnectedSpace`, `IsAlgClosed`, `CharZero`: as in Mathlib.
- `IsSolvableGroupScheme H` ([`Absolute.Borel`](Absolute/Borel.md)): the group of
  `K̄`-points of the base change of `H` to the algebraic closure `K̄ = AlgebraicClosure K` is
  solvable (`Group.IsSolvable`). For `K` algebraically closed this says that the abstract group
  of points of `H` is solvable, that is, `H` is a solvable linear algebraic group.
- **Automorphisms.** `Aut H` is the group of automorphisms of `H` in the category of group
  schemes over `Spec K`, `α ^ m` is the `m`-th power in that group, and `α.asIso.hom : H ⟶ H`
  is the underlying homomorphism.
- **Maximal tori.** For a commutative group scheme `T` and a homomorphism `j : T.toGrp ⟶ H`,
  `IsMaximalTorus j` ([`Torus.Maximal`](Torus/Maximal.md)) says that `T` is a torus, that `j`
  is a closed immersion, and that `j` factors through no strictly larger closed torus of `H`.
  A homomorphism `β : T ⟶ T` of commutative group schemes has an underlying homomorphism of
  group schemes `CommGroupScheme.groupHom β : T.toGrp ⟶ T.toGrp`.

## Statement and quantifiers

The proposition quantifies over:

- an algebraically closed field `K : Type u` of characteristic zero;
- a group scheme `H` over `Spec K` with instance arguments `Smooth H.X.hom`,
  `IsAffineHom H.X.hom` and `ConnectedSpace H.X.left`, and a hypothesis
  `IsSolvableGroupScheme H`: `H` is a connected solvable linear algebraic group;
- an automorphism `α : Aut H` and a natural number `m` with `0 < m` and `α ^ m = 1`.

It concludes that there are a commutative group scheme `T` over `Spec K`, a homomorphism
`j : T.toGrp ⟶ H` and a homomorphism `β : T ⟶ T` such that:

- `IsMaximalTorus j`: `j` is a maximal torus of `H`;
- `CommGroupScheme.groupHom β ≫ j = j ≫ α.asIso.hom`: `α` maps the maximal torus into itself,
  and `β` is its restriction.

This is the statement
[`FiniteOrderStableMaximalTorusStatement`](FiniteOrderStableMaximalTorusStatement.md) with the
additional hypothesis `IsSolvableGroupScheme H`. The hypothesis `0 < m` is needed also here:
for the solvable group `H = 𝔾_a ⋊ 𝔾_m` (`t · x = t x`) and `α = Int(u)` with `u ≠ 1` in
`𝔾_a`, a maximal torus mapped into itself by `α` is normalized by `u`, hence centralized by it
(in a connected solvable group the normalizer of a maximal torus is its centralizer), but the
centralizer of every maximal torus `u'𝔾_m u'⁻¹` meets `𝔾_a` trivially.

## Source

R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968),
source ID `steinberg-1968-endomorphisms-linear-algebraic-groups`, file
`Steinberg--Endomorphisms of linear algebraic groups--1968.pdf`. Page numbers are printed page
numbers; the PDF page is the printed page plus 2.

- p.51, definition: "An automorphism of an algebraic group G will be called semisimple if it
  can be achieved by conjugation by a semisimple element of some algebraic group containing G."
- Theorem 7.5, p.51: "Every semisimple automorphism σ of an algebraic group G fixes a Borel
  subgroup and a maximal torus thereof."
- 7.6, p.51: "If G in 7.5 is solvable, then σ fixes a maximal torus."

Steinberg works with linear algebraic groups over an algebraically closed field.

Steinberg's proof of 7.6 (pp.51-52) writes `G = TU` with `T` a maximal torus and `U` the
unipotent radical, realizes `σ` as conjugation by a semisimple element `s` of a larger group,
uses the conjugacy of maximal tori to find `u ∈ U` with `us` semisimple and normalizing `T`,
and reduces the claim to showing that `us` is conjugate to `s`, which is proved by induction on
the length of the derived series of `U` (pp.51-52). This is explanation only.

## Derivation from the source

- **Connected solvable linear algebraic group.** `[IsAlgClosed K]`, `[Smooth H.X.hom]`,
  `[IsAffineHom H.X.hom]`, `[ConnectedSpace H.X.left]` and `IsSolvableGroupScheme H`.
  Steinberg allows `G` disconnected; its maximal tori are those of the identity component,
  which every automorphism maps onto itself, so the connected case carries the content.
- **Finite order in characteristic zero.** An automorphism `α` of `H` with `α ^ m = 1` and
  `m > 0` is induced by conjugation by the generator of the factor `ℤ/mℤ` of the semidirect
  product `H ⋊ ℤ/mℤ`, in which `ℤ/mℤ` acts through `α`. That generator has finite order; in
  characteristic zero an element of finite order of a linear algebraic group is semisimple,
  because the unipotent part of its Jordan decomposition has finite order and the only unipotent
  element of finite order is `1`. So `α` is semisimple in Steinberg's sense, and 7.6 gives a
  maximal torus `T` with `σT = T`.
- **"σ fixes T"** is stated as the factorization
  `CommGroupScheme.groupHom β ≫ j = j ≫ α.asIso.hom`, that is, `α` maps `T` into itself. For an
  automorphism this is equivalent: `α(T)` is a maximal torus contained in `T`, hence equal to
  it.

## Scope

All objects are in universe `u`. The proposition does not state anything for semisimple
automorphisms of infinite order, in positive characteristic, or that `β` is an automorphism of
`T` (it is one, because `α` has finite order).
