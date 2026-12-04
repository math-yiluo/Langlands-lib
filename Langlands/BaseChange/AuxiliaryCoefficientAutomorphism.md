# Supercuspidal coefficients under automorphisms of `GL_N`

Let `K` be a nonarchimedean local field and `θ` a group automorphism of
`GL_N(K)` which is a homeomorphism (`θ` and `θ⁻¹` continuous) and preserves
every standard block unipotent subgroup `B.unipotentSubgroup K`. This module
shows that composition with `θ` preserves supercuspidal matrix coefficients.
It is applied to the entrywise action of a field automorphism `τ`
(`entrywiseAut`), which appears in the Galois sum defining the auxiliary test
on `GL_m(E)` in `Langlands.BaseChange.AuxiliaryMatchingAssembly`, a variant
of the test of Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.2
(printed p. 186).

## Statements

* `subrepresentationCompEquiv`, `isIrreducible_comp`: subrepresentations of
  `ρ ∘ θ` and `ρ` are the same submodules, so `ρ ∘ θ` is irreducible when
  `ρ` is.
* `isSmoothVector_comp`: a smooth vector of `ρ` is smooth for `ρ ∘ θ`.
* `fixedVectors_comp`: the vectors fixed by an open subgroup `M` under
  `ρ ∘ θ` are those fixed by `θ(M)` under `ρ`.
* `coinvariantsKer_comp`, `subsingleton_coinvariants_comp`: the coinvariants
  of `ρ ∘ θ` for a subgroup `M` are those of `ρ` for `θ(M)`.
* `map_conjugateUnipotent`: `θ` maps the conjugate `g U g⁻¹` of a standard
  block unipotent subgroup to `θ(g) U θ(g)⁻¹`.
* `isSupercuspidal_comp`: `ρ ∘ θ` is supercuspidal when `ρ` is.
* `isSupercuspidalCoefficient_comp`: if `f` satisfies
  `IsSupercuspidalCoefficient`, so does `f ∘ θ`.
* `entrywiseAut_mem_unipotentSubgroup_iff`: the entrywise action of a field
  automorphism preserves the standard block unipotent subgroups.

## Proof

* Admissibility: smoothness passes to `ρ ∘ θ` through the open subgroups
  `θ⁻¹(M)`, and the space of vectors fixed by `M` under `ρ ∘ θ` is the
  finite-dimensional space of vectors fixed by the open subgroup `θ(M)` under
  `ρ` (open because `θ⁻¹` is continuous).
* Jacquet modules: the coinvariant relations `ρ(θ(n)) v - v`, `n ∈ M`, are
  the relations `ρ(n') v - v`, `n' ∈ θ(M)`. For `M = g U g⁻¹` with `U` a
  standard block unipotent subgroup, `θ(M) = θ(g) U θ(g)⁻¹`, so the vanishing
  for all proper block parabolics and all conjugates carries over.
* The coefficient `g ↦ ℓ(ρ(θ g) w)` of `ρ ∘ θ` is `f ∘ θ`; the functional `ℓ`
  stays smooth because `(ρ ∘ θ)^∨(k) = ρ^∨(θ k)`.
* Membership in `U` is described by entries equal to `0` or to those of the
  identity matrix (`BlockShape.mem_unipotentSubgroup_iff`,
  `BlockShape.mem_parabolic_iff`), conditions preserved by an injective ring
  homomorphism fixing `0` and `1`.
