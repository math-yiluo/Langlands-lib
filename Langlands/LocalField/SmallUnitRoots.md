# Small roots and small coboundaries in unit groups of local fields

This module isolates the local analytic input used to show that regular semisimple
(twisted) conjugacy classes of unitary similitudes are open in their characteristic-polynomial
fibres.

## Power map properties

`PowerMapProperties d A`, for a commutative topological group `A`, says that the `d`-th power
map `a ↦ a ^ d` has finite kernel and is an open map. The property is transported along
topological group isomorphisms (`PowerMapProperties.of_equiv`) and holds for finite products
when it holds for every factor (`PowerMapProperties.pi`).

- `powerMapProperties_units_field`: for a characteristic-zero nonarchimedean local field `K`
  and `d ≠ 0`, the units `Kˣ` have the power map properties. The kernel consists of `d`-th
  roots of unity, so it is finite. The image of the power map is open by the Library lemma
  `Langlands.GaloisCohomology.Local.isOpen_range_powMonoidHom`. The power map onto its image is a continuous surjective
  homomorphism of σ-compact, locally compact groups, so it is open by the open mapping theorem
  (`MonoidHom.isOpenMap_of_sigmaCompact`).
- `powerMapProperties_units_finiteAlgebra`: the same holds for the units of a finite reduced
  algebra `A` over such a field, with its module topology. `A` is Artinian and reduced, so it
  is the product of its residue fields at its maximal ideals (`IsArtinianRing.equivPi`).
  Each residue field is a finite extension, hence again a characteristic-zero nonarchimedean
  local field. The algebra isomorphism is linear, hence a homeomorphism for the module
  topologies.

`HasSmallRoots d A` says that near the identity the identity is the only `d`-th root of unity,
and that the `d`-th powers of any neighbourhood of the identity form a neighbourhood of the
identity. `PowerMapProperties.hasSmallRoots` derives it in a `T₁` group: a finite set of
non-identity roots of unity is closed, and an open map sends neighbourhoods of `1` to
neighbourhoods of `1`.

## Small coboundaries

Let `τ` be an endomorphism of a commutative group `A`, write `N(t) = ∏_{i<d} τ^i(t)` and
`P_i = ∏_{j<i} τ^j(t)`. `map_prod_partialNorms` is the identity

`τ(∏_{i<d} P_i) = (∏_{i<d} P_i) · N(t) · t^{-d}`,

which follows by induction on `d` from `τ(P_i) · t = P_{i+1}`.

`HasSmallRoots.eventually_exists_coboundary`: if `A` is a commutative topological group with
small `d`-th roots and `τ` is continuous, then for every neighbourhood `U` of `1`, every `s`
close enough to `1` with `N(s) = 1` can be written `s = τ(c) c⁻¹` with `c ∈ U`. Proof: choose
a small `t` with `t^d = s`. Then `N(t)^d = N(s) = 1` and `N(t)` is close to `1`, so `N(t) = 1`.
With `c = (∏_{i<d} P_i)⁻¹`, the identity above gives `τ(c) c⁻¹ = s`, and `c` lies in `U`
when `t` is small, by continuity of `t ↦ c`.

## Provenance

The module's statements are derived. Arthur and Clozel use the same mechanism in
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (Annals of
Mathematics Studies 120, 1989), Chapter 1, §3, printed p. 21. There, since `t ↦ t^ℓ` is an
isomorphism near `1` of the points of a torus over `F`, those points parametrize near `1` the
`σ`-conjugacy classes in the points over `E`. The coboundary lemma is a version of this
argument for an abstract commutative group with small roots.
