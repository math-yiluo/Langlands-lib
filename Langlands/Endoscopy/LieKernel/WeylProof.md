# Weyl integration on the rational Lie algebra

Module `Langlands.Endoscopy.LieKernel.WeylProof`.

This module proves `Langlands.Endoscopy.LieKernel.WeylStatement` (module
`Langlands.Endoscopy.LieKernel.Weyl`) as the theorem `Langlands.Endoscopy.LieKernel.weyl`.

Let `F` be a nonarchimedean local field of characteristic zero, `G` a connected reductive group
over `F` with rational Lie algebra `𝔤 = Space G`, and `P : Kernel G ψ` kernel data whose torus
measures are coherent (`CoherentMeasures`). For a normalization `N : P.Normalization` and a set
`C : Cartans G` of representatives `x_i` of the rational conjugacy classes of regular Cartans,
the statement asserts, for every Schwartz–Bruhat function `f` and every adjoint-invariant `h`
with `f · h` integrable for `P.dx`:

- each function `z ↦ (N.b z / N.a) · lieDiscriminantFactor F z · P.J z f · h z` is integrable
  on `Cartan G x_i` for the self-dual measure `P.dZ x_i`, and
- `∫ f h dP.dx = Σ_i (weylOrder G x_i)⁻¹ ∫_{Cartan G x_i} (N.b z / N.a) ·
  lieDiscriminantFactor F z · P.J z f · h z dP.dZ x_i`,

and the same with `h = 1` (`Kernel.WeylIntegration`). The case `h = 1` is the Weyl integration
formula for the Lie algebra, (7.7.1) of R. E. Kottwitz, *Harmonic analysis on reductive p-adic
groups and Lie algebras*, in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay
Math. Proc. 4 (2005), p. 423, for `f ∈ C_c^∞(𝔤)` and measures `dḡ dX` compatible with `dY`.
Here the measures are the self-dual ones of `P`, and the factor `N.b z / N.a` converts them into
measures matched with Haar measure through the exponential; one factor
`lieDiscriminantFactor F z` of `|D(z)|` sits inside the normalized orbital integral `P.J z f`.
The extension to products `f · h` with `h` adjoint-invariant and `f · h` integrable, including
the integrability of each Cartan integrand, is not part of (7.7.1); this module derives it from
the decomposition `WeylProof.dx_eq_sum` of the measure `P.dx` itself, by push-forward and Fubini
(module `WeylReduction`). The hypotheses of the statement that `h` vanishes off the regular
locus and is locally constant on it are not used by the proof.

## Statements

- `WeylProof.dx_eq_sum`: if `0 < weylOrder G x_i` for all `i` and almost every point of `𝔤`
  is regular for `P.dx`, then
  `P.dx = Σ_i (weylOrder G x_i)⁻¹ • ((cartanDensity N x_i · P.dZ x_i) ⊗ ν_i).map orb_i`, where
  `orb_i (z, T g) = g⁻¹ • z` (`WeylFibres.orb`) and `ν_i` is the quotient measure on
  `torus G x_i \ G(F)`.
- `weyl : WeylStatement`.

## Proofs

`WeylProof.dx_eq_sum`. By `WeylConcrete.map_orbit_cartan` the `i`-th summand is `P.dx`
restricted to the image `I_i` of `WeylFibres.generic x_i × torus G x_i \ G(F)` under `orb_i`
(the factor `weylOrder G x_i` cancels). The sets `I_i` are measurable
(`WeylFibres.measurableSet_image`) and pairwise disjoint (`WeylFibres.disjoint_image`), so the
sum is `P.dx` restricted to their union, and every regular point lies in some `I_i`
(`WeylFibres.exists_mem_image`); since the regular points are conull, the restriction is `P.dx`.

`weyl`. The following are used:

- `RegularLocusProof.regularLocus` (`RegularLocusStatement`): regular points are conull for
  every Haar measure on `𝔤`, and for regular `x` almost every `z` in `Cartan G x` (for every
  Haar measure) is regular with `torus G z = torus G x`;
- `cartans` (`CartansStatement`): `0 < weylOrder G x` for regular `x`;
- `P.dx` and `P.dZ x_i` are Haar measures (`HarmonicAnalysis.isAddHaarMeasure_selfDualMeasure`,
  `WeylConcrete.isAddHaarMeasure_dZ_dQ`).

For almost every `z ∈ Cartan G x_i`, `z` is regular with the torus of `x_i`, hence with the Cartan
of `x_i` (`WeylCartanFacts.cartan_eq_iff_torus_eq`), so `z ∈ WeylFibres.generic x_i`,
`N.b z = N.b x_i` (`WeylDensity.b_eq_of_cartan_eq`) and
`cartanDensity N x_i z = (N.b z / N.a) · lieDiscriminantFactor F z ^ 2`. Together with
`WeylProof.dx_eq_sum`, `WeylConcrete.measurable_cartanDensity` and `WeylFibres.measurable_orb`,
these are the hypotheses of `weylSum_one_of_eq_sum_map` (the ordinary formula) and
`weylSum_of_eq_sum_map` (the extension to `f · h`) of the module `WeylReduction`. There one
factor `lieDiscriminantFactor F z` of the density is absorbed into the normalized orbital
integral `P.J z f`, and the inner integral over `torus G x_i \ G(F)` is the orbital integral at
`z`.
