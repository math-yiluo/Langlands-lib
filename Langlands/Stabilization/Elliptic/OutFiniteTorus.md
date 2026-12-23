# A maximal torus of the centralizer and the normalizer of the centralizer

The module `Langlands.Stabilization.Elliptic.OutFiniteTorus` is the matrix core of the
finiteness of `Out(G')` for endoscopic data
(`Langlands.Stabilization.Elliptic.UntwistedOutFiniteProof`). It works in a star-stable model.

## Setting

A term `S : Setting n` consists of:

- a subgroup `G` of `GL_n(ℂ)` that is polynomially defined, closed and connected, stable under
  conjugate transpose (`star`), whose unitary part `K = G ∩ U(n)` is connected and whose Lie
  algebra `𝔤 = lieSubmodule G _` is stable under multiplication by `i`;
- a unitary `d` with `d ^ m = 1` for some `m > 0`, normalizing `G`;
- an element `s ∈ G` such that a matrix commutes with `s` exactly when it commutes with `d`.

Put `Z = G ∩ Z(s)` (`Setting.Z`) and let `G'` be its identity component (`Setting.G'`,
`Langlands.LinearLieGroup.identityComponent`).

## Main result

**Theorem** (`Setting.exists_separating_map`). There is `Φ : GL_n(ℂ) → (Fin n → Fin n)` such
that, for `x, y ∈ G` normalizing `Z`, `Φ x = Φ y` implies `x⁻¹ y ∈ G'`.

So the set of cosets `x G'` with `x ∈ G ∩ N(Z)` has at most `n ^ n` elements. Kottwitz proves
the finiteness of `Aut(s, ρ) / Ĥ` in *Stable trace formula: cuspidal tempered terms*, Duke Math.
J. 51 (1984), §7.2, printed p. 630. In this model the module proves a bound for it without root
data.

## Proof

- `Setting.exists_polar`. For `y ∈ G`, let `L` be the logarithm of the positive matrix `y* y`,
  a Hermitian element of `𝔤`. The positive polar factor of `y` is `exp (L / 2)`, and the unitary
  factor `y exp (-L / 2)` lies in `K`. Moreover `L` commutes with every unit commuting with `y`
  and `y*`.
- `Setting.exists_torus`. There is a maximal commutative subspace `𝔱` of the Lie algebra `𝔨`
  of `K` commuting with `d`, with a regular element `H₀`: every element of `𝔨` commuting with
  `H₀` lies in `𝔱`. Apply `exists_fixed_torus` (`Langlands.Endoscopy.Data.OutFixedTorus`) to
  `K`, `d` and the unitary polar factor `u` of `s`. It gives `𝔱`, a regular `H₀` fixed by
  `Ad d`, and `Y ∈ 𝔱` with `u = exp Y`. By regularity `i L ∈ 𝔱` for the logarithm `L` from
  `exists_polar`. So every `T ∈ 𝔱` commutes with `u` and with `exp (L / 2)`, hence with `s`,
  hence with `d`.
- `Setting.commute_d_of_commute_torus`. An element of `𝔤` commuting with `𝔱` commutes with
  `d`: by maximality of `𝔱`, its skew-Hermitian part and `i` times its Hermitian part lie in
  `𝔱`.
- `Setting.mem_G'_of_commute`. An element `y ∈ G` commuting with `𝔱` lies in `G'`. Write
  `y = u exp (L / 2)` as in `exists_polar`. Then `L` commutes with `𝔱`, so `i L ∈ 𝔱` by
  maximality, and `L` commutes with `d`. The unitary factor `u ∈ K` commutes with `𝔱`, so it is
  `exp Y` for some `Y ∈ 𝔱`. This step applies `exists_mem_expUnit_eq_of_commute` from
  `Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus` to the compact connected
  group `K` with the invariant trace form. Exponentials of elements of `𝔤` commuting with `d`
  lie in `G'` (`expUnit_mem_G'`), so both factors lie in `G'`.
- `Setting.exists_mapsTo`. Every coset `x G'` with `x ∈ G ∩ N(Z)` contains an element whose
  conjugation maps `𝔱` into itself. The group `G ∩ N(Z)` is polynomially defined
  (`isPolynomiallyDefined_N`) and stable under conjugate transpose (`star_mem_normalizer`). So it
  contains `P = x* x` and all its real positive powers `exp (t L)`, where `L` is the logarithm
  of `P`. For `T ∈ 𝔱`, conjugation by `exp (t L)` maps the one-parameter group
  `exp (r T) ⊆ G' ⊆ Z` into `Z`, and differentiating shows that `L T - T L` commutes with `s`,
  hence with `d`. With `θ = Ad d`, this says that `θ L - L` commutes with `𝔱`, so it is
  `θ`-fixed by `commute_d_of_commute_torus`. Then `θ ^ m L = L + m (θ L - L)` and `θ ^ m = 1`
  give `θ L = L`. So the positive polar factor `q = exp (L / 2)` lies in `G'`. The unitary
  factor `u = x q⁻¹` normalizes `K' = G' ∩ U(n)`. Hunt's conjugacy theorem in the compact group
  `K'` (`exists_conj_mem_of_isCompact`) gives `k ∈ K'` with `k u⁻¹ H₀ u k⁻¹ ∈ 𝔱`. By regularity of
  `H₀`, conjugation by `x q⁻¹ k⁻¹ = (k u⁻¹)⁻¹` maps `𝔱` into itself.
- The weight map `Langlands.Stabilization.Elliptic.OutFiniteWeights.exists_weight_map`, applied
  to `𝔱`, gives `Φ`. Representatives of `x G'` and `y G'` that normalize `𝔱` and have the same
  image under `Φ` act in the same way on `𝔱`. So the quotient of the two commutes with `𝔱`, and
  lies in `G'` by `mem_G'_of_commute`.
