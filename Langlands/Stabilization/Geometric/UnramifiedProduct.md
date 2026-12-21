# Products of geometric distributions with bounded classes at unramified places

Module `Langlands.Stabilization.Geometric.UnramifiedProduct`.

## Setting

`G : GlobalKGroup F` is a global `K`-group over a number field `F`, `Z` a central induced torus
and `ζ : Z.Character` a central character. `V ⊆ S` are finite sets of places. A space of tests
`TV : GeometricTests ζ V` on the height domain `G^Z_V` carries a basis `DV : DistributionBasis ζ V TV`
of geometric distributions, written `Γ(G^Z_V, ζ_V)`. In the same way, `TS` and `DS` give the
basis `Γ(G^Z_S, ζ_S)` (module `Langlands.Stabilization.Geometric.DistributionBasis`).
`GeometricTests` requires `V` and `S` to contain the archimedean places, so `S \ V` consists of
finite places. `K(G^V_S)` is `Z.unramifiedClasses V S`, the bounded conjugacy classes of
`G^V_S / Z^V_S` (module `Langlands.Stabilization.Geometric.UnramifiedClasses`).

`GlobalKGroup.restrictPoints G h` restricts a point of `G_S` to the places of a subset `V ⊆ S`,
on the corresponding tuple of local components. A point of `G_S` is determined by its
restrictions to `V` and to `S \ V`.

## The structure `GlobalCentralTorus.UnramifiedProduct DV DS`

The fields are the following.

- `subset : V ⊆ S`.
- `stabilizer`: if `z · y = h y h⁻¹` with `y, h ∈ G^V_S` and `z ∈ Z^V_S`, then
  `ζ^V_S(z) = 1`. So every class of `G^V_S` modulo `Z^V_S` is orbital for `ζ^V_S`, in particular
  every bounded class. Arthur derives this from the triviality of `ζ^V_S` on `Z(o^V_S)` (`ζ` is
  unramified outside `V`). Mathematically, such a `z = h y h⁻¹ y⁻¹` lies in the derived group,
  and the central torus meets the derived group in a finite group. So `z` has finite order and
  lies in the maximal compact subgroup `Z(o^V_S)`. The module does not prove this.
- `tests`, `equivariant`: a space of functions `g` on `G^V_S` with
  `g(z y) = ζ^V_S(z)⁻¹ g(y)` for `z ∈ Z^V_S`. For instance, the Hecke functions with this
  central character, which contain the unit `u^V_S`.
- `tensor`, `tensor_apply`: a bilinear map `f, g ↦ f ⊗ g` into `TS.space`. At a point `p` of
  `G^Z_S` it takes the value `f(p_V) g(p^V)` if the restriction `p_V` lies in `G^Z_V`, and `0`
  otherwise. Here `p^V` is the restriction to `S \ V`. Requiring the values in `TS.space` is a
  condition on the test spaces.
- `orbital`, `orbital_support`: a linear form `σ^V_S(k)` on `tests` for every bounded class `k`.
  It vanishes on every test that vanishes on `k`. It stands for the normalized orbital integral
  over `k`.
- `pair`, `pair_apply`: the coordinates `pair e k ∈ DS.Γ →₀ ℂ` of the product `e × k` in the basis
  `DS`, for `e ∈ DV.Γ` and `k ∈ K(G^V_S)`. They are characterized on product tests by
  `Σ_d (pair e k)(d) · d(f ⊗ g) = e(f) · σ^V_S(k)(g)`, where `d(·)` and `e(·)` are the invariant
  linear forms `DistributionBasis.invariant`.
- `productClass`, `productClass_mem`: for an orbital class `c` (an element of
  `ζ.OrbitalClass V`) and a bounded class `k`, an orbital class `productClass c k` for `S`. It
  contains every point of `G_S` whose restriction to `V` lies in `c` and whose restriction to
  `S \ V` lies in `k`. Its type `ζ.OrbitalClass S` contains the height condition (a
  representative in `G^Z_S`). It also contains the condition on its semisimple part: `ζ_S` is
  trivial on the central stabilizer.
- `pair_orbital`: for orbital `c`, `pair (DV.orbital c) k` is the single basis vector
  `DS.orbital (productClass c k)` with coefficient `1`. So the normalizations of the orbital
  vectors of `DV` and `DS` and of the forms `σ^V_S(k)` are compatible, as for product measures
  on centralizers.

Mathematically (the module does not prove this), the product class exists. Write
`c = Z.orbit (Z.domain V) j x` and `k = Z.orbit ⊤ j' y`. A bounded element has height in the image
of `a_Z`, so the glued point `(x, y)` lies in `G^Z_S`. Let `(h, h')` with `h ∈ G^Z_V` and
`h' ∈ G^V_S` be a conjugator. Multiplying `h` by an element of the archimedean split centre puts
`(h, h')` into `G^Z_S` without changing the conjugation. So the points described in
`productClass_mem` lie in the `G^Z_S`-orbit of `(x, y)` modulo `Z_S`. The same adjustment and
`stabilizer` give the condition on the central stabilizer of the semisimple part. The existence
of the whole structure is a compatibility condition on the two bases. The basis for `S` must be
chosen so that it contains the products of the orbital vectors for `V` with the orbital
distributions of bounded classes, and so that its spaces contain all the products `e × k`.

## Elliptic classes

`UnramifiedProduct.ellipticClasses P` is Arthur's set `K^V_ell(G,S)`. It is the set of bounded
classes `k` for which some `e ∈ Γ(G^Z_V, ζ_V)` has `e × k` with a nonzero coordinate at an element
of the elliptic subset `DS.Γell` of `Γ(G^Z_S, ζ_S)`.

## Source

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002),
§2, pp. 31–32. Since `ζ^V_S` is trivial on `Z(o^V_S)`, every `k ∈ K(Ḡ^V_S)` gives a distribution
`σ^V_S(k)` in `Γ_orb(G^V_S, ζ^V_S)`. For `γ ∈ Γ(G^Z_V, ζ_V)`, Arthur writes
`γk = γ × σ^V_S(k)` for the associated element of `Γ(G^Z_S, ζ_S)`. He writes `K^V_ell(G,S)` for
the set of `k ∈ K(Ḡ^V_S)` such that `γk ∈ Γ_ell(G,S,ζ)` for some `γ`. In the coefficients
(2.8), `γ_M k` is understood as a finite linear combination of elements of `Γ(M^Z_S, ζ_S)`
(p. 32), which is why `pair` takes values in finitely supported coordinates.
