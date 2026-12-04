# Interval components of the packet space of one cuspidal datum of `GL_n`

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumIntervalComponentStatement` works in
the namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It states, as the proposition
`GeneralLinearCuspidalDatumIntervalComponentStatement`, the consequence of the spectral
decomposition of Mœglin–Waldspurger (§II.3) for one cuspidal datum that is used at unramified
places. It does not prove it.

## Statement

Let `F` be a number field and `r, k : ℕ`. Let `d : Fin k → ℕ` with
`hd : ∑ j, (d j + 1) = r + 1`, and let `S j` be cuspidal realizations of `GL_{d j + 1}`
(`CuspidalOperatorRealization F (d j)`), each trivial on the positive split centre of its block
(`CuspidalPairPoles.IsTrivialOnSplitCentre`). Let `y` be a vector of canonical
`L²([GL_{r+1}])` such that some `v` in the packet space `cuspidalDatumPacketSpace F r d hd S`
(`Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`) has `⟪v, y⟫ ≠ 0`. Then there are:

- a grouping of the blocks into `l` intervals: lengths `m : Fin l → ℕ`, a bijection
  `e : (Σ i, Fin (m i)) ≃ Fin k` from the positions `(i, u)`, `u < m i`, to the blocks, and a
  labelling block `c i` of each interval. The block `c i` is `e (i, u)` for some `u`, every block
  `e (i, u)` has the size `d (c i) + 1`, and `hsize : ∑ i, m i * (d (c i) + 1) = r + 1`;
- actual spectral presentations `Q i` of the labels `S (c i)`
  (`CuspidalSpectralPresentation.{0, 0}`);
- an additive Haar measure `dz` on the interval centre space
  `IntervalCentreSpace m (fun i => d (c i) + 1)`, the real vectors `z` with
  `∑_i m i (d (c i) + 1) z_i = 0`;
- a continuous linear map `B` from canonical `L²([GL_{r+1}])` to `L²(dz)` with values in
  `ℓ²(ℕ, ℂ)`,

such that:

1. `B y ≠ 0`;
2. the kernel of `B` is invariant under the right translation action `canonicalL2RightAction`;
3. at every finite place `p` outside the exceptional sets of all `Q i`, there are interval
   Satake parameters `a i : Fin (m i * (d (c i) + 1)) → ℂˣ` whose multisets are the Speh
   multisets `∑_{j < m i} |ϖ_p|^{(m i + 1)/2 − (j + 1)} · (eigenvalues of Q i at p)`. If a
   vector `x` of `L²` fixed by `GL_{r+1}(𝒪_p)` satisfies the standard spherical Hecke equations
   `T_i x = c_i(t) x` for a multiset `t` (`standardHeckeElement`, `standardHeckeScalar`), then for
   every `i`, almost everywhere in `z`,
   `c_i(intervalEigenvalues m (d ∘ c + 1) hsize a q_p z) · (B x)(z) = c_i(t) · (B x)(z)`,
   where `q_p` is the residue cardinality.

## Relation to Mœglin–Waldspurger

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. 22
(1989), 605–674 (`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`).

- **The datum.** §II.1, pp. 643–645 (PDF pp. 40–42), fixes a conjugacy class `𝔛` of pairs
  `(M, V)` with `ρ` unitary, central character `ξ` on `Z_G(𝔸)`, and hypothesis `(1)`: if
  `N_i = N_j` and `ρ_i ≅ ρ_j[s]`, then `V_i = V_j`. For the data here, every `S j` is trivial on
  the positive split centre of its block. Its central character is then a character of a compact
  group, hence unitary, and the cuspidal forms of `S j` are square integrable, so `ρ` is unitary
  and `ξ = ∏_j ω_j` is trivial on `A_G`. If `N_i = N_j` and `ρ_i ≅ ρ_j[s]`, comparing the
  central characters on the positive split centre gives `s = 0`, and multiplicity one for the
  cuspidal spectrum of `GL_N` gives `S i = S j`. So hypothesis `(1)` holds. `L²_𝔛` is the
  completion of the images of the maps `A` of the pairs of `𝔛` (p. 645). It contains the packet
  space of the ordered tuple `(d, S)`, which is the closure of the image of the map `A` of that
  tuple (see `Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`).
- **The decomposition.** §II.3, pp. 647–649 (PDF pp. 44–46): for the interval data `p` of the
  class, the representations `I(J_p, z)`, `z ∈ Z(p)`, the maps `A_p` and the class spaces
  `L_{p}` of compatible collections of measurable fields with the weighted norm
  `∑_{p ∈ {p}} c_p ∫_{Z(p)} ⟪Φ_p(z), Φ_p(z)⟫ dz`. Théorème (i)–(ii) and the Corollaire, p. 649,
  identify `L²_𝔛` isometrically with the orthogonal sum `⊕_{{p}} L_{p}`. A single class
  component, or a single representative coordinate, can have a kernel on `L²_𝔛`.
- **Construction of `B`.** If `y` is not orthogonal to the packet space, its orthogonal
  projection to `L²_𝔛` is nonzero. Its image in `⊕_{{p}} L_{p}` is nonzero, so some class
  component is nonzero, and some representative coordinate `Φ_p` of it is nonzero. The interval
  datum `p` groups the blocks of a pair of `𝔛`, which is a permutation of the blocks of
  `(d, S)`; this gives `l`, `m`, `e` and the labels `c`. In each interval all blocks carry the
  same space, so they have the same size and the label `S (c i)`. `B` sends a vector to the
  coordinate `Φ_p` of the class component of the image of its projection to `L²_𝔛`. The
  weighted norm gives `c_p ‖Φ_p‖² ≤ ‖Φ‖²`, so `B` is continuous. The projection and the
  isometry are `G(𝔸)`-equivariant, and `G(𝔸)` acts on the fields pointwise through the
  representations `I(J_p, z)`, so the kernel of `B` is invariant.
- **Hecke equations.** At a place where all data are unramified, `N(w_p, s)` is the identity on
  the spherical vector (p. 647). The spherical vector of `I(J_p, z)` carries the translated
  Speh parameters of the intervals, which are `intervalEigenvalues` at `z`. The coordinate map
  commutes with the spherical Hecke operators acting pointwise on the fields. For a spherical
  eigenvector `x` of `L²` with Hecke scalars `t`, this gives the equation of item 3.
- **Value space.** The completed fibres form a measurable field of separable Hilbert spaces over
  `Z(p)`, which on each of countably many measurable pieces is isomorphic to a constant field.
  An isometric embedding of each constant fibre into `ℓ²(ℕ, ℂ)` changes neither the kernel nor
  the Hecke equations. The real parametrization of `Z(p)` by imaginary parts is
  `IntervalCentreSpace`.

The statement records only these consequences of §II.3; the module does not prove them. The
module `Langlands.Automorphic.GeneralLinearResidualIntervalComponentFromDatum` combines it with
`GeneralLinearCuspidalDatumDetectionStatement` to obtain
`GeneralLinearResidualIntervalComponentStatement`.
