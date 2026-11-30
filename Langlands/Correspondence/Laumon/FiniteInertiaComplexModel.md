# Finite-image ℓ-adic representations of inertia and their complex finite models

Let `K` be a nonarchimedean local field, `Ω` a separable closure, and write
`I = Langlands.LocalGalois.SepClosed.absoluteInertia K Ω` and
`G^r = localAbsoluteUpperRamificationGroup K Ω r` for the absolute upper ramification groups.
This module brings a continuous ℓ-adic representation of `I` with finite image down to a
complex representation of the inertia group of a finite Galois subextension `L/K`. It also
computes the Swan conductor of a complex representation of finite inertia whose upper fixed
spaces vanish up to some `μ > 0` and are everything above it (a single upper break `μ` when
the representation is nonzero).

## Declarations

- `t2Space_end_moduleTopology`: the module topology on the endomorphisms of a
  finite-dimensional space over `PadicAlgCl ℓ` is Hausdorff. Matrices in a basis give a
  continuous injection into a Hausdorff space.
- `isOpen_ker_of_finite_range`: a continuous ℓ-adic representation (`IsLadicContinuous`)
  with finite image has an open kernel. The complement of the kernel is the preimage of a
  finite set of points, which is closed.
- `exists_finiteGalois_restriction_ker_le`: an open subgroup `N` of `I` contains the kernel
  of the restriction `SepClosed.absoluteInertiaRestriction K Ω L` to the inertia group of some
  finite Galois subextension `L`. This uses the Krull neighbourhood basis
  (`krullTopology_mem_nhds_one_iff_of_normal`).
- `localAbsoluteUpperRamificationGroup_le_absoluteInertia`: `G^r ≤ I` for `r ≥ 0`, from
  `absoluteUpperInertia` and antitonicity.
- `map_absoluteUpper_subgroupOf_inertia`: for `r ≥ 0`, restriction carries `G^r` (inside `I`)
  onto `Gal(L/K)^r` inside the inertia group of `L/K`. This rests on
  `Wintenberger.localAbsoluteUpperFiniteImage` and follows the argument in
  `Langlands.LocalFactor.Ramification.LocalWeilBreakProof`.
- `exists_finiteInertia_factorization`: a continuous ℓ-adic representation `B` of `I` with
  finite image is `B' ∘ restriction` for a homomorphism `B'` on the inertia group of some
  finite Galois `L/K`. The restriction is surjective (`absoluteInertiaRestrictionSurjectivity`)
  and its kernel lies in that of `B`; `B'` is the map induced on the quotient
  (`QuotientGroup.lift`, `QuotientGroup.quotientKerEquivOfSurjective`).
- `fixedVectors_absoluteUpper_eq_of_factorization`: for such a factorization and `r ≥ 0`, the
  `G^r`-fixed vectors of `B` are the `Gal(L/K)^r`-fixed vectors of `B'`
  (`fixedVectors_comp_eq_map` and `map_absoluteUpper_subgroupOf_inertia`).
- `exists_complex_transport`: let `e : PadicAlgCl ℓ ≃+* ℂ` be a field isomorphism. A
  representation over `PadicAlgCl ℓ` on a finite-dimensional space `X` is also a complex
  representation on `X`, where `c` acts as `e⁻¹(c)` (`Module.compHom`). The complex
  representation has the same dimension, and the same dimensions of fixed spaces under every
  subgroup (`rank_eq_of_equiv_equiv`).
- `exists_finiteInertia_complexModel`: let `B` be a continuous ℓ-adic representation of `I`
  with finite image. Then there are a finite Galois `L/K` and a complex representation `ρ` of
  the inertia group of `L/K` with `dim ρ = rank B` such that, for every `r ≥ 0`,
  `dim inertiaUpperFixedVectors ρ r = dim B^{G^r}`.
- `inertiaSwanConductor_eq_of_single_break`: let `ρ` be a complex representation of the
  inertia group of a finite extension, and suppose its Swan conductor is given by the
  weighted-break formula. If for some `μ > 0` the upper fixed space vanishes for
  `0 < u ≤ μ` and is everything for `u > μ`, then the Swan conductor is `μ · dim ρ`. The
  bound for the smallest break comes from `le_minimumUpperBreak_iff_fixed_eq_bot`, the bound
  for the largest from `maximumUpperBreak_lt_iff_fixed_eq_top` applied at `(μ + r)/2`, and the
  multiplicities sum to the dimension (`sum_upperBreakSupport`). If `ρ = 0` both sides vanish.
  `inertiaSwanConductor_eq_of_single_break_finiteGalois` is the case of a finite Galois
  subextension of `Ω`, where the weighted-break formula is
  `Langlands.Ramification.Local.finiteUpperBreakWeightedSwan`.

The module imports `Langlands.Correspondence.HenniartLadicClasses`,
`Langlands.LocalFactor.Ramification.LocalWeilBreakProof` and
`Mathlib.Topology.Instances.Matrix`. Its declarations depend at most on `propext`,
`Classical.choice` and `Quot.sound`.
