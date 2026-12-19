# Statement: every automorphism of a connected linear algebraic group fixes a Borel subgroup

`Langlands.GroupScheme.AutomorphismStableBorelStatement.{u} : Prop` is a statement-only,
`Prop`-valued definition. This module does not prove it, and it adds no other definitions,
theorems or axioms. It imports [`Absolute.Borel`](Borel.md), for `IsBorelSubgroup` and the
group-scheme vocabulary over a field.

## Lean statement

```lean
def AutomorphismStableBorelStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (H : GroupScheme (Spec (CommRingCat.of K))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [ConnectedSpace H.X.left] (α : Aut H),
      ∃ (B : GroupScheme (Spec (CommRingCat.of K))) (b : B ⟶ H) (γ : B ⟶ B),
        IsBorelSubgroup b ∧ γ ≫ b = b ≫ α.asIso.hom
```

## Objects and predicates used

- **Group schemes.** `GroupScheme S` is `Grp (Over S)`. For `H : GroupScheme S`, `H.X` is its
  scheme over `S`; `H.X.left` is the underlying scheme and `H.X.hom` its structure morphism.
  Morphisms `B ⟶ H` are homomorphisms of group schemes.
- `Smooth`, `IsAffineHom`, `ConnectedSpace`, `IsAlgClosed`: as in Mathlib.
- **Automorphisms.** `Aut H` is the group of automorphisms of `H` in the category of group
  schemes over `Spec K`, and `α.asIso.hom : H ⟶ H` is the underlying homomorphism of `α`.
- `IsBorelSubgroup b` ([`Absolute.Borel`](Borel.md)): `b` is a closed immersion, `B` is
  smooth, connected and solvable, and `b` does not factor through a strictly larger smooth
  connected solvable closed subgroup of `H`.

## Statement and quantifiers

For every algebraically closed field `K : Type u` (of any characteristic), every smooth,
affine, connected group scheme `H` over `Spec K` (a connected linear algebraic group) and every
automorphism `α` of `H`, there are a group scheme `B` over `Spec K`, a homomorphism
`b : B ⟶ H` and an endomorphism `γ : B ⟶ B` such that:

- `IsBorelSubgroup b`: `b` is a Borel subgroup of `H`;
- `γ ≫ b = b ≫ α.asIso.hom`: `α` maps the Borel subgroup `B` into itself, and `γ` is its
  restriction to `B`.

`H` is not assumed to be reductive, and `α` is not assumed to have finite order.

**"Maps into itself" and "fixes".** For an automorphism the two agree: if `α` maps `B` into
itself, then the image `α(B)` is again a Borel subgroup (an automorphism preserves maximal
smooth connected solvable closed subgroups), and it is contained in `B`; by maximality
`α(B) = B`. The Lean statement only asks for the factorization `γ ≫ b = b ≫ α.asIso.hom`; it
does not state that `γ` is an automorphism.

## Source

R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968),
source ID `steinberg-1968-endomorphisms-linear-algebraic-groups`, file
`Steinberg--Endomorphisms of linear algebraic groups--1968.pdf`. Page numbers are printed page
numbers; the PDF page is the printed page plus 2.

- Theorem 7.2, p.49: "Let G be a linear algebraic group and σ an endomorphism of G onto G,
  then σ fixes a Borel subgroup of G."
- Lemma 7.3, p.49: "Let G be a connected linear algebraic group, σ an endomorphism of G onto
  G, and B a Borel subgroup fixed by σ. Then the map φ : G × B → G defined by
  φ(x, b) = x b σx⁻¹ is surjective."

Steinberg works with linear algebraic groups over an algebraically closed field, in any
characteristic.

Steinberg derives 7.2 from 7.3 (p.49): for a Borel subgroup `B`, `σB` is a Borel subgroup, so
`y σB y⁻¹ = B` for some `y`; applying 7.3 to `Int(y) ∘ σ` writes `y⁻¹ = x b y σx⁻¹ y⁻¹`, so
`y = b⁻¹ x⁻¹ σx` and `σ` fixes `xBx⁻¹`. Lemma 7.3 reduces to semisimple `G`, and is proved by
showing that the image of `φ` is closed (completeness of `G/B`) and that its differential is
onto at a suitable point (pp.49-50). This is explanation only.

## Derivation from the source

- **Connected linear algebraic group.** `[IsAlgClosed K]`, `[Smooth H.X.hom]`,
  `[IsAffineHom H.X.hom]`, `[ConnectedSpace H.X.left]`. Steinberg allows `G` disconnected; the
  Borel subgroups of `G` are those of its identity component, which an endomorphism of `G` onto
  `G` maps onto itself, so the connected case carries the content.
- **Automorphisms only.** An automorphism of `H` is an endomorphism of `H` onto `H`, so the
  statement is the case of Theorem 7.2 for automorphisms. Surjective endomorphisms that are not
  automorphisms (for example Frobenius maps in positive characteristic) are not covered.
- **"σ fixes B"** (σB = B) is stated as the factorization `γ ≫ b = b ≫ α.asIso.hom`, which is
  equivalent for automorphisms as explained above.

## Related Library results

- [`Absolute.BorelStatement`](BorelStatement.md) states existence and conjugacy of Borel
  subgroups.
- [`Absolute.BorelConjugateCoverStatement`](BorelConjugateCoverStatement.md) states the case
  `σ = id` of Lemma 7.3: the conjugates of a Borel subgroup cover the group.
