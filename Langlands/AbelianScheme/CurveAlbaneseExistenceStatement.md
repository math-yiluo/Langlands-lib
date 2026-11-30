# Existence of the Albanese pair of a smooth proper curve over a field

Module `Langlands.AbelianScheme.CurveAlbaneseExistenceStatement`, namespace
`Langlands.AbelianScheme`. The module states the proposition
`CurveAlbaneseExistenceStatement` and does not prove it.

## Statement

The universe is `u`. For every field `k` in universe `u`, every scheme `C` in
universe `u` and every morphism `c : C ⟶ Spec k` with
`IsSmoothProperCurve c`, there exist

- an abelian scheme `J` over `Spec k` (an abelian variety over `k`), and
- a morphism of schemes `F : pullback c c ⟶ J.X.left` from `C ×_k C` to `J`,

such that `IsAlbanese c J F`.

Both predicates are defined in `Langlands/AbelianScheme/CurveAlbanese.lean`
(see `CurveAlbanese.md`): `IsSmoothProperCurve c` says that `c` is smooth of
relative dimension one, proper and geometrically connected, so `C` is a
complete nonsingular curve over `k`; `IsAlbanese c J F` says that `F` is a
`k`-morphism vanishing on the diagonal and that every `k`-morphism
`φ : C ×_k C ⟶ B` to an abelian variety `B` vanishing on the diagonal is
`F ≫ hom f` for a unique homomorphism `f : J ⟶ B`. No base point on `C` is
assumed, and `k` is an arbitrary field.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`), for a complete nonsingular
curve `C` over a field `k`:

- Theorem 1.1 (PDF p. 2): there exists an abelian variety `J` over `k` (the
  Jacobian of `C`) with a morphism of functors `P⁰_C → J` that is an
  isomorphism whenever `C(T)` is nonempty.
- §2 (PDF p. 6): if `C` has genus zero, then `J = 0`.
- §6 (PDF p. 20), for `C` of genus `g > 0`: the map
  `F : C × C → J`, `(P₁, P₂) ↦ f^P(P₁) - f^P(P₂)`, is defined over `k`
  whether or not `C` has a `k`-rational point, and is zero on the diagonal.
  Proposition 6.4 (PDF p. 20): for every abelian variety `A` over `k` and
  every map `φ : C × C → A` with `φ(Δ) = 0` there is a unique homomorphism
  `ψ : J → A` with `ψ ∘ F = φ`. Remark 6.5 (PDF p. 21): `(J, F)` is the
  Albanese variety of `C` in the sense of Lang, characterized by this
  universal property.

For positive genus the statement is therefore Proposition 6.4 with the
Jacobian of Theorem 1.1, translated as in `CurveAlbanese.md`: maps of
varieties over `k` are `k`-morphisms, abelian varieties over `k` are the
abelian schemes over `Spec k`, `φ(Δ) = 0` is vanishing on the diagonal, and
`ψ ∘ F` is written `F ≫ hom ψ`.

The statement also covers genus zero, which §6 excludes. There the pair is
the zero abelian variety `J = 0` of §2 with the zero map `F`. Its universal
property follows from J. S. Milne, *Abelian varieties*, in the same volume,
author's revision of January 2, 2022 (registered as
`milne-abelian-varieties-1986-author-2022`), Corollary 3.9 (PDF p. 6): every
rational map from a unirational variety to an abelian variety is constant.
Over an algebraic closure `k̄`, a complete nonsingular curve of genus zero
is the projective line, so `C_k̄ ×_k̄ C_k̄` is rational; a `k`-morphism
`φ : C ×_k C ⟶ B` is therefore constant over `k̄`, and if it vanishes on the
diagonal its constant value is zero, so `φ` is the zero map. The zero
homomorphism is the only homomorphism from `J = 0`, which gives existence
and uniqueness.
