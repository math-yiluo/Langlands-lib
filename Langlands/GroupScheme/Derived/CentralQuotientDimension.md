# Derived subgroups under quotients by central subgroups

`Langlands.GroupScheme.Derived.CentralQuotientDimension` works over a field `k` with group
schemes over `Spec k`. It proves that a flat surjective homomorphism of connected reductive
groups whose kernel is central restricts to an isogeny of derived subgroups. In particular the
Lie algebras of the two derived subgroups have the same dimension.

## Mathematical background

Let $q\colon G\to Q$ be a quotient map of connected reductive groups whose kernel $Z$ is
central. The image of $G_{\rm der}$ is a closed connected subgroup of $Q$. It contains the
commutators of $Q$, because $q$ is faithfully flat. It is contained in $Q_{\rm der}$. So
$q(G_{\rm der})=Q_{\rm der}$. The kernel of $G_{\rm der}\to Q_{\rm der}$ is
$Z\cap G_{\rm der}$. This lies in the intersection of the centre of $G$ with $G_{\rm der}$,
which is finite. So $G_{\rm der}\to Q_{\rm der}$ is an isogeny of smooth groups, and the two
groups have the same dimension. This is standard structure theory of reductive groups. The
module gives a proof in the Library's language of group functors, from results that the
Library holds.

## Statements

Throughout, `d : D ⟶ G` and `e : E ⟶ Q` are derived subgroups (`IsDerivedSubgroup d`,
`IsDerivedSubgroup e`). `hd.map he q : D ⟶ E` is the map that `q : G ⟶ Q` induces between
them (`IsDerivedSubgroup.map` of `Langlands.GroupScheme.Derived.Functoriality`).

* `IsDerivedSubgroup.flat_surjective_map`: `G` and `Q` are connected reductive and `q` is
  flat and surjective. Then the underlying scheme morphism of `hd.map he q` is flat and
  surjective.
* `IsDerivedSubgroup.isFinite_kernel_map_of_central_kernel_points`: `G` and `Q` are connected reductive. Every point
  `x : T ⟶ G.X` with `x ≫ q.hom.hom = 1` lies in `(center G).carrier T`. Then the structure
  morphism of `kernel (hd.map he q)` is finite.
* `IsDerivedSubgroup.lieDimension_eq_of_central_quotient`: with both sets of hypotheses (and
  the instances `IsAffineHom D.X.hom`, `IsAffineHom E.X.hom` that `Lie.dimension` needs),
  `Lie.dimension D = Lie.dimension E`.
* `RelativeRoot.IsFppfQuotient.mem_center_of_comp_eq_one`: `z : Z ⟶ G` is central
  (`IsCentral z`) and `q` is an fppf quotient of `G` by `SubgroupFunctor.range z`
  (`RelativeRoot.IsFppfQuotient`). Then every point of `G` killed by `q` lies in the centre
  of `G`.

## Implemented proofs

**Flatness and surjectivity.** `CoverPreimage.derivedSubgroup_smooth_connected_affine` shows
that `D` is smooth, connected and affine. `q` is quasi-compact, because the structure morphisms
of `G` and `Q` are affine. `HomImage.exists_image` factors `d ≫ q` as a flat, surjective,
quasi-compact homomorphism `fac : D ⟶ C` followed by a closed subgroup `inc : C ⟶ Q`.

* The range of `inc` contains the derived subgroup. The range of `d` contains all
  commutators (`IsDerivedSubgroup.containsCommutators`).
  `PerfectQuotientImage.containsCommutators_range_of_factor` shows that the range of `inc`
  then contains all commutators of `Q`. `derivedSubgroup_le_range` of
  `Langlands.GroupScheme.Derived.Basic` gives `range e ≤ range inc`.
* The range of `inc` lies in the derived subgroup. `IsDerivedSubgroup.map_comp` gives
  `fac ≫ inc = hd.map he q ≫ e` on underlying schemes. `fac` is flat, surjective and
  quasi-compact, hence an effective epimorphism of schemes. `e` is a closed immersion, hence
  a monomorphism. `PerfectQuotientImage.exists_lift_of_effectiveEpi` therefore factors `inc`
  through `e`, which gives `range inc ≤ range e`.

So `inc` and `e` represent the same subgroup functor. `IsRepresentedBy.isoOfIsRepresentedBy`
gives an isomorphism `φ : C ≅ E` with `φ.hom ≫ e = inc`. Since `e` is a monomorphism,
`hd.map he q = fac ≫ φ.hom` (`IsRepresentedBy.hom_ext`). This is flat and surjective,
because `fac` is and `φ.hom` is an isomorphism.

**Finite kernel.** `derivedCentralIntersectionFiniteness` (the published proof of
`DerivedCentralIntersectionFinitenessStatement`) gives a closed subgroup `c : Cc ⟶ D` with
range `(center G).comap d` and finite structure morphism. Let `y` be a point of the kernel
of `f := hd.map he q`, and let `x` be its image in `D`. Then `x ≫ d ≫ q = x ≫ f ≫ e = 1`
(`kernelPointsEquiv`, `map_comp`). By hypothesis `x ≫ d` is central, so `x` lies in the range
of `c`. `IsRepresentedBy.factorHom` factors `kernelι f` as `t ≫ c`. Here `kernelι f` is a
closed immersion and so is `c`, so `t` is a closed immersion (`IsClosedImmersion.of_comp`).
Since `t` lies over the base, the structure morphism of the kernel is `t` followed by the
finite structure morphism of `Cc`, which is finite.

**Lie dimension.** `D` and `E` are smooth by `derivedSubgroup_smooth_connected_affine`. The
map `f` is flat by the first theorem. It is locally of finite type, because its composite with
the structure morphism of `E` is the structure morphism of `D`. Its kernel is finite by the
second theorem, so `HomIsogeny.locallyQuasiFinite_of_finite_kernel` makes it locally
quasi-finite. `Lie.finrank_kernel_eq_of_flat_locallyQuasiFinite` then gives equal Lie
dimensions.

**Central kernel.** A point `x` of `G` with `x ≫ q = 1` comes from a point of `kernel q`
(`kernelPointsEquiv`), so it lies in the range of `kernelι q`. The last clause of
`IsFppfQuotient` identifies that range with the range of `z`, so `x = y ≫ z` for some point
`y` of `Z`. `IsCentral z` puts it in the centre.
