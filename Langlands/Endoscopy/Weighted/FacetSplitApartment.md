# The fixed apartment as the cocharacter space of a maximal split torus

The module `Langlands.Endoscopy.Weighted.FacetSplitApartment` states how the
fixed apartment `t.flat e ∅` of inherited data `Y : Inherited t S W v₀ e P`
is the real cocharacter space of a maximal split torus of the chart group
`Y.C.G`, and proves from this that the root vectors `t.rootVectors e R` form
a root set, that is, `RootSetStatement` of `FacetWeightSplitReduction`.

## The structure `Inherited.SplitApartment`

A term `Z : Y.SplitApartment` consists of

- a commutative group scheme `Z.torus` over `F` with a morphism
  `Z.incl : Z.torus.toGrp ⟶ Y.C.G` that is a maximal split torus
  (`Z.maximal : IsMaximalSplitTorus Z.incl`);
- a `ℤ`-linear restriction `Z.restrict : D.X →ₗ[ℤ] characterLattice Z.torus`
  from the characters of the chart torus;
- a real linear isomorphism
  `Z.emb : RealTorusSpace.V Z.torus ≃ₗ[ℝ] t.flat e ∅` from
  `ℝ ⊗ X_*(Z.torus)` onto the fixed apartment;

subject to four conditions:

- `pairing`: for a character `χ` of the chart torus and `v` in
  `ℝ ⊗ X_*(Z.torus)`, the value `e (Z.emb v) (ratMap D.X χ)` equals
  `RealTorusSpace.eval Z.torus (Z.restrict χ) v`;
- `roots`: a character `ψ` of `Z.torus` is a relative root of `Z.incl`
  exactly when `ψ ≠ 0` and `ψ = Z.restrict (D.datum.root a)` for some
  `a ∈ R`;
- `isometry`: for every rational point `n` of the normalizer of `Z.incl`,
  `‖Z.emb (normalizerAction Z.incl n v)‖ = ‖Z.emb v‖`;
- `apartment`: for every cocharacter `ν` of `Z.torus`, the cocharacter
  `groupHom ν ≫ Z.incl` of `Y.C.G` lies in the apartment of the chart `Y.C`
  (`Y.C.InApartment`), with weights `χ ↦ ⟨Z.restrict χ, ν⟩` on the
  characters of the chart torus.

These are the facts of Borel–Tits theory for a maximal split torus `S'`
inside a maximal torus `T` defined over `F` (Borel–Tits, *Groupes
réductifs*, Publ. Math. IHÉS 27 (1965), §§4–5; Borel, *Linear algebraic
groups*, 2nd ed., §§20–21): the relative roots `Φ(S', G)` are the nonzero
restrictions of the absolute roots `Φ(T, G)`, and the relative Weyl group
`N(S')/Z(S')` acts on `ℝ ⊗ X_*(S')` through elements of the absolute Weyl
group, hence isometrically for a Weyl-invariant metric.

`SplitApartmentStatement` asserts that for an invariant metric
(`t.Invariant e`) every `Y : Inherited t S W v₀ e P` has a term of
`Y.SplitApartment`. Its binders are those of `RootSetStatement` except the
bound `N`, and its only hypothesis is `t.Invariant e`: it has neither the
good-characteristic and rank bounds nor the position of `v₀`. The module states
`SplitApartmentStatement` and does not prove it.

## Dual vectors of characters

For `Z : Y.SplitApartment`, `Z.charVector` is the additive map from
`ℚ ⊗[ℤ] characterLattice Z.torus` to `t.flat e ∅` sending `x` to the vector
dual, for the inner product, to the functional
`z ↦ RealTorusSpace.pair Z.torus (toReal _ x) (Z.emb.symm z)`
(`inner_charVector`). On a character `ψ` this functional is
`z ↦ RealTorusSpace.eval Z.torus ψ (Z.emb.symm z)`
(`inner_charVector_toRat`). The module proves:

- `rootVector_eq`: `t.rootVector e a` is the dual vector of
  `toRat (Z.restrict (D.datum.root a))`, by comparing inner products with
  `Transport.inner_rootVector` through `pairing`;
- `charVector_toRat_eq_zero_iff`: the dual vector of `toRat ψ` is zero only
  for `ψ = 0`, since characters of a split torus are detected on its real
  cocharacter space (`Geometry.Building.eq_zero_of_eval_eq_zero`);
- `mem_rootVectors_iff`: the elements of `t.rootVectors e R` are exactly the
  dual vectors of the relative roots of `Z.incl`, from `rootVector_eq`,
  `charVector_toRat_eq_zero_iff` and `roots`;
- `inner_charVector_weylAction`: for a rational point `n` of the normalizer,
  the dual vectors of `weylAction Z.incl n ψ` and `weylAction Z.incl n φ`
  have the inner product of those of `ψ` and `φ`.

For the last one, `N = Z.emb ∘ normalizerAction Z.incl n ∘ Z.emb⁻¹` is a
linear isometry of `t.flat e ∅` by `isometry`, so it preserves inner
products. By `RealTorusSpace.eval_aut`, `N` maps the dual vector of `ψ` to
that of `weylAction Z.incl n ψ`, since the two have the same inner products
with every `N w`.

## Proof of `rootSet_of_splitApartment`

The theorem `rootSet_of_splitApartment` proves `RootSetStatement` from
`SplitApartmentStatement`. Given the hypotheses of `RootSetStatement`, the
statement provides `Z : Y.SplitApartment`, using `t.Invariant e`. The
Library's theorem `relativeRootSystem` (Borel–Tits 5.8; Milne 25.16–25.17)
applied to `Z.incl` gives a crystallographic root pairing `Q` on
`relativeRootSpan Z.incl` whose roots are the images `toRat α` of the
relative roots, and whose Weyl group maps onto the range of
`relativeWeylAction Z.incl`.

Let `α` be a relative root, with `Q.root j = toRat α`. The reflection
`Q.reflection j` lies in the image of the Weyl group
(`RootPairing.Equiv.reflection_weightEquiv`), so it equals
`relativeWeylAction Z.incl n` for a rational point `n` of the normalizer.
Then `toRat (weylAction Z.incl n α) = -toRat α`, and for each relative root
`β` there is an integer `m`, the pairing of `Q` in `ℤ`
(`RootPairing.reflection_apply_root'`), with
`toRat (weylAction Z.incl n β) = toRat β - m • toRat α`. Writing `a` and
`b` for the dual vectors of `α` and `β`, the dual vectors of
`weylAction Z.incl n α` and `weylAction Z.incl n β` are `-a` and
`b - m • a`.

By `inner_charVector_weylAction`, `⟪b - m • a, -a⟫ = ⟪b, a⟫`, so
`m ⟪a, a⟫ = 2 ⟪b, a⟫`. As `a ≠ 0`, this gives
`2 ⟪b, a⟫ / ⟪a, a⟫ = m`, an integer, and
`b - (2 ⟪b, a⟫ / ⟪a, a⟫) • a = b - m • a` is the dual vector of the
relative root `weylAction Z.incl n β` (`weylAction_mapsTo_relativeRoots`),
hence lies in `t.rootVectors e R` by `mem_rootVectors_iff`. Together with
`0 ∉ t.rootVectors e R` (`Transport.mem_rootVectors`), these are the three
conditions of `IsRootSet`.
