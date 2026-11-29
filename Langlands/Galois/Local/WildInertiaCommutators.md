# Wild inertia: commutators, `p`-power convergence and positive upper groups

Module `Langlands.Galois.Local.WildInertiaCommutators`, namespace
`Langlands.Ramification.Local`. The module contains no definitions.

Hypotheses throughout: `K` is a nonarchimedean local field (`[IsNonarchimedeanLocalField K]`,
with its valuative relation and topology) and `Ω` is a separable closure of `K`
(`[IsSepClosure K Ω]`). The group `Ω ≃ₐ[K] Ω` carries the Krull topology. Wild inertia is
`localWildInertia K Ω`, the closure of the union of the absolute upper ramification groups
`localAbsoluteUpperRamificationGroup K Ω v` for `v > 0`, and absolute inertia is
`LocalGalois.SepClosed.absoluteInertia K Ω`.

These are three standard properties of wild inertia (at finite levels: `G₀ / G₁` embeds in the
multiplicative group of the residue field and `G₁` is a `p`-group, Serre, *Local Fields*,
Chapter IV, §2; upper numbering, Chapter IV, §3), in the form used to compare an `ℓ`-adic
representation of inertia with a finite-image model:

1. inertia modulo wild inertia is abelian;
2. wild inertia is pro-`p`, `p` the residue characteristic;
3. the upper ramification groups of positive index lie in wild inertia.

The first two are reduced to finite Galois levels through the Library theorem
`absoluteUpperWildInertia` (module `Langlands.LocalFactor.Ramification.Herbrand.LocalAbsoluteImageProof`):
`localWildInertia K Ω` is the intersection, over the finite Galois subextensions `L` of `Ω / K`,
of the preimages under restriction `absoluteFiniteRestriction K Ω L` of the first lower
ramification group of `L / K`.

## Results

- `commutator_mem_localWildInertia (hx : x ∈ absoluteInertia K Ω) (hy : y ∈ absoluteInertia K Ω)
  : x * y * x⁻¹ * y⁻¹ ∈ localWildInertia K Ω`.
  By `absoluteUpperWildInertia` it suffices to show, for each finite Galois `L`, that the
  restriction `r` of the commutator to `L` lies in the first lower ramification group `G₁` of
  `L / K`. The restrictions of `x` and `y` lie in the inertia group of `L / K`
  (`SepClosed.absoluteInertiaRestriction`), which is the lower group `G₀`
  (`lowerRamificationGroup_zero`). For a uniformizer `ϖ` of `L`, the character
  `GaloisCohomology.Local.inertiaToResidueUnits` from `G₀` to the units of the residue field of
  `L` has commutative target, so it kills the commutator of the restrictions; its kernel is
  `G₁` (`GaloisCohomology.Local.ker_inertiaToResidueUnits`).
- `exists_pow_mem_of_mem_localWildInertia (hx : x ∈ localWildInertia K Ω) (hU : U ∈ 𝓝 1) :
  ∃ a : ℕ, x ^ ringChar 𝓀[K] ^ a ∈ U`.
  A neighbourhood `U` of `1` in the Krull topology contains the fixing subgroup of some finite
  Galois subextension `M` (`InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois`). The
  restriction of `x` to `M` lies in the first lower ramification group of `M / K`
  (`absoluteUpperWildInertia`), which is a `p`-group for `p = ringChar 𝓀[K]`
  (`GaloisCohomology.Local.isPGroup_lowerRamificationGroup_one`). So some power
  `x ^ p ^ a` restricts to the identity of `M`, i.e. lies in the kernel of
  `AlgEquiv.restrictNormalHom M`, which is the fixing subgroup of `M`
  (`IntermediateField.restrictNormalHom_ker`), hence in `U`.
- `localAbsoluteUpperRamificationGroup_le_localWildInertia (hu : 0 < u) :
  localAbsoluteUpperRamificationGroup K Ω u ≤ localWildInertia K Ω`.
  Directly from the definition of `localWildInertia` as the closure of the supremum over
  positive indices (`le_iSup₂`, then `Subgroup.le_topologicalClosure`).
