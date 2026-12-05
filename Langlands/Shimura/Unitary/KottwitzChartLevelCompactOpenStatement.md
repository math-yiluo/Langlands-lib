# The chart level is a compact open subgroup

The module `Langlands.Shimura.Unitary.KottwitzChartLevelCompactOpenStatement` states one
proposition, `Langlands.Shimura.KottwitzUnramified.ChartLevelCompactOpenStatement`, and proves
nothing.

## Setting

`K` is a CM field with totally real subfield `E`, `A` is a `K`-algebra that is
finite-dimensional over `ℚ`, `σ : SecondKindInvolution E K A` is an involution of the second
kind and `n` is a natural number. For a finite place `p` of `ℚ`, `LocalPoints σ p` is the group
`G(ℚ_p)` of points of the similitude group of `(A, σ)` over the completion `ℚ_p`
(`σ.rationalInvolution.Points (p.adicCompletion ℚ)`, module `KottwitzChart`): the pairs
`(g, μ)` of a unit `g` of `ℚ_p ⊗_ℚ A` and a unit `μ` of `ℚ_p` with `g σ(g) = μ`. Its topology
is the one the module `Adelic` installs on `Points`: `ℚ_p ⊗_ℚ A` carries its module topology
over `ℚ_p`, its group of units the topology of `u ↦ (u, u⁻¹)`, and `G(ℚ_p)` the subspace
topology of the product of the units of `ℚ_p ⊗_ℚ A` and of `ℚ_p`.

An unramified chart `c : UnramifiedChart σ p n` (module `KottwitzChart`) identifies
`ℚ_p ⊗_ℚ A` with the product `∏_{w ∣ p} M_n(K_w)` over the places `w` of `K` above `p`
(`MatrixProduct K p n`), in such a way that the transported involution is
`θ(x)_w = J · c_w(x_{w̄})ᵀ · J`, with `J` the antidiagonal matrix of ones and ring
homomorphisms `c_w : K_{w̄} → K_w` that carry integers to integers. Its level is

`c.level = { g ∈ G(ℚ_p) : the coordinates of g and of g⁻¹ lie in ∏_{w ∣ p} M_n(O_w) }`

(`UnramifiedChart.level`, the preimage of the units of the integral matrices
`integralMatrices K p n` under the coordinate map `pointUnit c.charts`;
`UnramifiedChart.mem_level` spells this out).

## Statement

`ChartLevelCompactOpenStatement.{u, v, w} σ n`: if `0 < n`, then for every finite place
`p : HeightOneSpectrum (𝓞 ℚ)` and every unramified chart `c : UnramifiedChart σ p n`, the set
`c.level` is open and compact in `LocalPoints σ p`.

The universe parameters are those of `E`, `K` and `A`; `σ` and `n` are explicit. There is no
hypothesis that `p` is unramified in `K`: openness and compactness hold for the level of every
chart.

## Mathematical content

The proposition is an instance of the elementary fact that the stabilizer of a lattice is a
compact open subgroup of the group of `ℚ_p`-points of a linear algebraic group; it is what
makes `c.level` a compact open subgroup in the sense in which Cartier's maximal compact
subgroups `K` are (Cartier, *Representations of p-adic groups: a survey*, Corvallis Part I
(1979), §3.5, printed p. 140).

- *Openness.* The coordinate map `pointUnit c.charts` is a continuous homomorphism from
  `G(ℚ_p)` to the units of `∏_w M_n(K_w)`: the chart isomorphism is `ℚ_p`-linear between
  finite-dimensional `ℚ_p`-vector spaces, hence a homeomorphism for the module topologies.
  Since `O_w` is open in `K_w`, the units `u` with `u` and `u⁻¹` in `∏_w M_n(O_w)` form an
  open subset of the units, and `c.level` is its preimage.
- *Compactness.* The same set is closed, because `O_w` is also closed in `K_w`. A point
  `(g, μ)` of `c.level` has integral coordinates, and so has `θ(g)`, because the maps `c_w`
  carry integers to integers. Hence `μ · 1 = g θ(g)` and `μ⁻¹ · 1 = g⁻¹ θ(g⁻¹)` are integral.
  Since `n > 0`, the scalar `μ` then lies in `ℚ_p ∩ O_w = ℤ_p` for a place `w` above `p`, and
  so does `μ⁻¹`: the multiplier `μ` is a unit of `ℤ_p`.
  So `c.level` is homeomorphic to a closed subset of
  `∏_w M_n(O_w) × ∏_w M_n(O_w) × ℤ_p^×` (coordinates of `g`, of `g⁻¹`, and the multiplier),
  which is compact.

The hypothesis `0 < n` is needed. A chart with `n = 0` identifies `K_w ⊗_K A` with the zero
ring, which forces `A = 0`. Then `G(ℚ_p)` is the group `ℚ_p^×` of multipliers, every point lies
in `c.level`, and `c.level` is the whole group `G(ℚ_p) ≅ ℚ_p^×`, which is not compact. The
same hypothesis appears in `KottwitzLocal.FramePolynomialExistenceStatement` (module
`KottwitzSphericalExistenceStatements`), whose Markdown gives the same reason.

## Use

With this proposition, `c.level` is a compact open subgroup of `LocalPoints σ p`, a
`CompactOpenLevel` (module `Levels`), which is what averaging over the level and the Hecke
algebra of the level as a spherical Hecke algebra need. Openness and compactness of `c.level`
at the place `rationalPrimePlace p` are the fields `baseOpen` and `baseCompact` of the structure
`KottwitzLocal.TestDatum` (module `KottwitzLocalTestDatum`); this proposition gives them at
every finite place.
