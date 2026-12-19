# A torus of a reductive model with maximally split generic fibre: the proof

`Langlands.Geometry.Building.reductiveModelTorus` proves the unchanged
proposition `Langlands.Geometry.Building.ReductiveModelTorusStatement.{u}`
for every universe `u`, with no added hypothesis.
[Statement and sources](ReductiveModelTorus.md)

Let \(F\) be a nonarchimedean local field with ring of integers
\(R=\mathcal O_F\) and residue field \(k\), let \(G\) be a group scheme over
\(F\) and let \(N\) be an integral model of \(G\) whose group scheme
\(\mathcal G=\) `N.group` is reductive. The proof follows the route
described on the statement page, except that the generic fibre is shown to be
maximally split by conjugacy of maximal tori inside a Borel subgroup over
\(F\) rather than by Borel, *Linear algebraic groups*, Proposition 20.6.

## A Borel subgroup over \(\mathcal O_F\) and a torus in it

The ring \(R\) is a henselian local ring
(`BruhatTits.IntegralModels.henselianLocalRing_integer`) with finite residue
field. Conrad, *Reductive group schemes* (2014), Corollary 5.2.14, p. 159,
proved in the Library as `Langlands.GroupScheme.henselianFiniteResidueQuasiSplit`
([proof](../../GroupScheme/RelativeLevi/HenselianQuasiSplitProof.md)), gives a
relative Borel subgroup `i : B ⟶ 𝒢` over \(R\). It is a relative parabolic
subgroup, so `B` is smooth and affine over \(R\).

The special fibre \(B_k\) has a maximal torus `i₀ : T₀ ⟶ B_k`
(`exists_isMaximallySplitMaximalTorus`; only maximality is used). A torus over
a field is a relative torus (`IsTorus.relativeTorus`), so
`HenselianTorusLifting.liftData` lifts `i₀` to a closed subgroup
`t₀ : 𝒯 ⟶ B` over \(R\) that is a relative torus, together with an
isomorphism of its special fibre with `T₀` under which the special fibre of
`t₀` is `i₀`. Relative tori are commutative
(`RelativeTorus.IsTorus.commGroupScheme`), so `𝒯` is a commutative group
scheme over \(R\). By `IsMaximalTorus.iso_comp`, the special fibre of `t₀` is
a maximal torus of \(B_k\).

## Maximality in every fibre of \(\mathcal G\)

`isMaximalTorus_closedPointFibre_of_residue` moves this from the residue
field base change to the fibre at the closed point of \(\operatorname{Spec}R\).
The fibre of `B` at the closed point is a parabolic subgroup of the connected
reductive fibre of \(\mathcal G\), and a maximal torus of a parabolic subgroup
is a maximal torus of the ambient group (`IsMaximalTorus.comp_parabolic`). So
the fibre of `t₀ ≫ i` at the closed point is a maximal torus of the fibre of
\(\mathcal G\). The composite `t₀ ≫ i` is a closed subgroup
(`relativeParabolicClosed` makes `i` closed), and its maximal-torus locus is
open (`IsReductive.isOpen_maximalTorusLocus`). Every point of
\(\operatorname{Spec}R\) specializes to the closed point, so this open set
contains every point: `t₀ ≫ i` is fibrewise a maximal torus.

## The generic fibre is maximally split

Let \(g\colon\operatorname{Spec}F\to\operatorname{Spec}R\). By
`IsFibrewiseMaximalTorus.fieldPoint` the generic fibre \(\mathcal T_F\to
\mathcal G_F\) is a maximal torus, and by `IsRelativeBorelSubgroup.fieldPoint`
the generic fibre \(B_F\to\mathcal G_F\) is a Borel subgroup of the connected
reductive group \(\mathcal G_F\). The torus \(\mathcal T_F\) factors through
\(B_F\) via the generic fibre of `t₀`.

The field lemma `isMaximallySplitMaximalTorus_of_factor_geometricBorel` shows
that a maximal torus `t : T ⟶ G` of a connected reductive group over a field
\(k\) that factors through a Borel subgroup `b : B ⟶ G` defined over \(k\) is
maximally split. Its proof:

1. `IsGeometricBorelSubgroup.exists_maximalSplitTorus_centralizer_le_range`
   gives a maximal split torus `a : A ⟶ G` whose centralizer lies in `B`.
2. `exists_maximalTorus_extension_of_finiteType` gives a maximal torus
   `i₁ : T₁ ⟶ G` through which `a` factors. Since \(G\) is quasi-split (it has
   the Borel subgroup `b`), `quasiSplitMaximalTorusCentralizer` shows that
   `i₁` represents the centralizer of `a`; hence `i₁` factors through `b`.
3. Both `t` and `i₁` give maximal tori of the smooth connected solvable group
   `B` (`IsMaximalTorus.of_comp`). By `solvableMaximalTorusConjugacy` they
   are conjugate by a \(k\)-rational point of `B`, and
   `conjugacy_eq_of_subgroup_factor` turns this into a conjugacy inside `G`.
4. Conjugating `a` by that point gives a maximal split torus of `G`
   (`IsMaximalSplitTorus.comp_iso`) that factors through `t`.

Applied to \(\mathcal T_F\subseteq B_F\subseteq\mathcal G_F\), the lemma shows
that the generic fibre of `t₀ ≫ i` is a maximally split maximal torus of
\(\mathcal G_F\).

## Assembling the conclusion

The torus `T` of the statement is \(\mathcal T_F\), with `t` the generic fibre
of `t₀ ≫ i` followed by the identification `N.genericIso` of
\(\mathcal G_F\) with \(G\); `IsMaximallySplitMaximalTorus.comp_iso`
transports maximal splitness along it. The integral model `TN` of `T` has
group scheme `𝒯` and the identity as generic identification. `𝒯` is smooth
over the local ring \(R\) (`RelativeTorus.IsTorus.smooth_of_isLocalRing`) and
affine because it is a closed subgroup of the affine `B`; hence it is flat and
of finite type. It is reductive by `relativeTorusReductive`.
The morphism of integral models `TN.Hom N t` is `t₀ ≫ i`.

The main theorem is elaborated with `maxHeartbeats` raised to 1000000.
