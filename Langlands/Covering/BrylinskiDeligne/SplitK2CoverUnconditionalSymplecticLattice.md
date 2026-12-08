# Splitting symplectic cover push-outs and realizing lattice data

Both theorems are in `Langlands.Covering.BrylinskiDeligne.SplitK2Cover`.

## Push-outs of covers of the split symplectic group

For a field `k : Type u` and `r : ℕ`, `SymplecticPushoutSplitCriterion k r`
is the proposition proved by `exists_symplecticPinning_pushout_split_iff k r`.
It asserts the existence of a split pinning `p` of \(\mathrm{Sp}_{2(r+1)}\)
whose coroots span the cocharacter lattice, together with a
numbering `e : p.base.support ≃ Fin (r + 1)` of the simple roots with Cartan
matrix `CartanMatrix.C (r + 1)` and a Weyl-invariant quadratic form `Q` with
value \(1\) at the coroot of the long simple root `e.symm (Fin.last r)`.

For this pinning and form, take any compatible simply connected derived cover
and Chevalley model `M`, any bisector datum `δ` for `Q`, and any presented cover
`S : SteinbergTorusCover q M δ E` on a group `E : Type v`. For every Steinberg
symbol `s : SteinbergSymbol k A` with values in a commutative group `A : Type w`,
the push-out `SplitK2CoverPushout.extension S s` has a homomorphic section if
and only if \(s(a,b)=1\) for all \(a,b\in k^\times\). A section is a group
homomorphism `σ` from the rational points to `SplitK2CoverPushout.Cover S s`
with `(SplitK2CoverPushout.extension S s).rightHom (σ g) = g` for every `g`.
The universes `u`, `v` and `w` are arbitrary.

Unfolding the abbreviation gives exactly the conclusion of
`symplecticPushout_split_iff`. The proof applies that theorem to
`typeCQuadraticForm`, which
proves `TypeCQuadraticFormStatement`, and to
`SplitK2Cover.pushoutSplitIffOfCorootValueOne`, which proves
`PushoutSplitIffOfCorootValueOneStatement`.
[Conditional theorem](SplitK2CoverSymplectic.md),
[type C quadratic form](TypeCQuadraticFormProof.md),
[coroot splitting criterion](PushoutSplitIffOfCorootValueOneProof.md).

## Presented covers for lattice data

`exists_presentedCover_of_latticeDatum q M 𝔈` takes a split pinning `p` of an
affine group scheme `G` over `k : Type u`, a simply connected derived cover
`C → D → G` with `C` affine and compatible pinning `q`, and a Chevalley model
`M` of the pinned root datum of `C`. For any Weyl-invariant quadratic form `Q`
and lattice datum `𝔈 : LatticeDatum p Q E` on a group `E : Type v`, it gives a
bisector datum `δ` for `Q` with `Nonempty (LatticeDatum.Iso δ.incarnation 𝔈)`
and a group `E' : Type u` with `Nonempty (SteinbergTorusCover q M δ E')`.
The universes `u` and `v` are arbitrary.

The proof applies `exists_cover_of_latticeDatum` to `incarnationEssSurj`,
which proves `IncarnationEssSurjStatement`. The conditional theorem first
uses essential surjectivity to obtain `δ` and the isomorphism, then uses
`nonempty_steinbergTorusCover` for that `δ`.
[Conditional theorem](SplitK2CoverExistence.md),
[essential surjectivity](IncarnationEssSurjProof.md).

## Relation to Gan–Gao

In §16.1.2, printed p. 265, Gan and Gao choose the invariant quadratic form
for the symplectic double cover by assigning value \(1\) to the coroot of the
long simple root. They number this root first there. In §16.3, printed p. 268,
they put it last and use the same normalization on the restriction from
\(\mathrm{GSp}_{2r}\) to \(\mathrm{Sp}_{2r}\). They identify the restriction of
their degree-two cover with the classical metaplectic double cover. The first
Lean theorem uses the same normalization, with the long root last and rank
`r + 1`, to characterize algebraic splitting for an arbitrary Steinberg symbol.
Identifying the push-out in this theorem with the classical metaplectic double
cover requires a separate comparison.

In §2.6, printed pp. 200–201, Gan and Gao describe incarnation from bisector
data \((D,\eta)\) to Brylinski–Deligne lattice data and cite Weissman for its
essential surjectivity. The second Lean theorem combines this property with
existence of a presented cover for every bisector datum.

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), pp. 187–275. Registered source
`gan-gao-2018-langlands-weissman-program`.
