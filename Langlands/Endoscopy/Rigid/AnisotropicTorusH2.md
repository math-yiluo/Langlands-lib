# `H²(Γ, T(K)) = 0` for an anisotropic torus over a local field

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Corollary 3.7(1) (printed p. 575), whose proof uses
the vanishing of `H²(Γ, T)` for an anisotropic torus `T` over a local field `F`. This module proves
that vanishing for the Library's carriers: `K` is a separable closure of `F`, `Γ = Gal(K/F)` with
its Krull topology, `T` a torus over `F` (`IsTorus`) with `IsAnisotropic T`, and the coefficients
are the `K`-points `affinePoints T.toGrp K` with the Galois action by conjugation. A `2`-cocycle
is `IsTwoCocycle` (locally constant on `Γ × Γ`, inhomogeneous cocycle identity) and a coboundary
is `IsTwoCoboundary` (`c(σ, τ) = σ(b(τ)) · b(στ)⁻¹ · b(σ)` for a locally constant `b`). The
proof is direct and case by case; it does not go through Tate–Nakayama duality.

## Lattice facts

- `exists_finiteGalois_le`: every finite-dimensional subextension `E` of `K/F` lies in a finite
  Galois one, read on fixing subgroups.
- `exists_finiteGalois_lattice_trivial`: for `T_K` split, the Galois actions on the character and
  cocharacter lattices are trivial on the fixing subgroup of a finite Galois subextension (from
  `torusLatticeGaloisContinuity`).
- `cocharacter_eq_zero_of_fixed`: for anisotropic `T`, a `Γ`-fixed cocharacter `ν` of `T_K` is
  `0`. Proof: the action on characters factors through a finite quotient `Γ/N`; for a character
  `χ`, the orbit sum of `χ` over `Γ/N` (`CocharacterAveraging.orbitSum`) is `Γ`-fixed, hence `0`
  by `IsAnisotropic.galoisFixed_character_eq_zero`; pairing it with the fixed `ν` gives
  `|Γ/N| · ⟨χ, ν⟩ = 0`, so `⟨χ, ν⟩ = 0` for all `χ`, and `ν = 0` by perfectness of the pairing
  (`isPerfPair_latticePairing`).

## Continuity

- `isLocallyConstant_smul`: for a connected reductive `G` over `F` and `g ∈ G(K)`, the orbit map
  `σ ↦ σ • g` is locally constant: the coordinates of `g` lie in a finite subextension
  (`IdentityComponent.exists_finite_fixing_algHoms`), so the stabiliser of `g` is open.
- `exists_finiteGalois_rightInvariant₂`: a locally constant function on `Γ × Γ` is invariant under
  right translation in each variable by the fixing subgroup of one finite Galois subextension
  (compactness of `Γ × Γ`).

## The three cases

All cases use the tensor model of the points: for `X = X_*(T_K)` with its Galois representation
`ψ` (`latticeRepresentation`, a free `ℤ`-module by `latticeRepresentation_free`), evaluation
`coefficientPointEquiv : Kˣ ⊗ X ≃ T(K)` is an isomorphism, and `coefficientPointEquiv_smul` says
it intertwines the diagonal Galois action on `Kˣ ⊗ X` with the action on `T(K)`
(`tensorPointIso` is a morphism of representations).

- `isTwoCoboundary_of_nonarchimedean` (`F` a nonarchimedean local field): the cocycle, transported
  to `Kˣ ⊗ X`, is right invariant under the fixing subgroup of a finite Galois `L₀` on which `ψ` is
  also trivial (`exists_finiteGalois_lattice_trivial`, `exists_finiteGalois_rightInvariant₂`), and
  `X` has no nonzero invariants (`cocharacter_eq_zero_of_fixed`). The finite-level coboundary
  theorem `GaloisCohomology.Local.exists_coboundary_of_finiteLevel` then gives a right-invariant
  `1`-cochain `f` with `c = ∂f`; its image in `T(K)` is locally constant by
  `GaloisCohomology.Local.isLocallyConstant_of_rightInvariant`.
- `exists_eq_div_conj` (Hilbert 90 for `K/F` with `F ≅ ℝ`): a unit `w` of `K` with `w · s(w) = 1`,
  `s` complex conjugation, equals `v / s(v)`, with `v = 1 + w` if `w ≠ -1` and `v = x - s(x)` for
  any `x` with `s(x) ≠ x` if `w = -1`.
- `exists_eq_conj_smul_mul` (`F ≅ ℝ`): every `s`-fixed `a ∈ T(K)` is `s(b) · b`. Since
  `ν + s(ν)` is `Γ`-fixed, `s` acts by `-1` on `X`, so `s` acts on `Kˣ ⊗ X` as `-(τ ⊗ 1)` with
  `τ` the action of `s` on `Kˣ`. The sequence `Kˣ → Kˣ → Kˣ` given by `1 - τ` and `1 + τ`
  (additively) is exact by `exists_eq_div_conj`, and stays exact after `⊗ X` because `X` is free,
  hence flat (`Module.Flat.rTensor_exact`). An `s`-fixed `x` lies in the kernel of `(1 + τ) ⊗ 1`,
  so `x = ((1 - τ) ⊗ 1) y = s(y) + y`.
- `isTwoCoboundary_of_real` (`F ≅ ℝ`): `Γ = {1, s}` is discrete, and
  `isTwoCoboundary_iff_orderTwoValue` reduces the claim to writing the `s`-fixed value
  `orderTwoValue s c` (`IsTwoCocycle.smul_orderTwoValue`) as `s(b) · b`, which is
  `exists_eq_conj_smul_mul`.
- For `F ≅ ℂ`, `Γ` is trivial (`ArchimedeanGalois.eq_one_of_complex`) and every cocycle is a
  coboundary (`isTwoCoboundary_of_forall_eq_one`).

## Main theorem

`isTwoCoboundary_of_isAnisotropic`: for `F` carrying a local invariant (`IsLocalInvariant F K inv`:
a nonarchimedean local field of characteristic zero, or `F ≅ ℝ`, or `F ≅ ℂ`), an anisotropic torus
`T` over `F` and a `2`-cocycle `c` of `Γ` in `T(K)`, `c` is a coboundary. It splits
`IsLocalInvariant` into its cases and applies the three results above.
