# A lattice reduction of a lisse sheaf has the same Swan conductors

The module `Langlands.Correspondence.Laumon.LatticeReductionSwanProof` proves
`Langlands.Henniart.Laumon.LatticeReductionSwanStatement` of
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs` as the theorem
`latticeReductionSwan`, in the statement's universe `u`:

for an integral scheme `C`, nonempty opens `U` and `W`, an ideal `Q` of the integral closure of
`Γ(C, W)` in `K(C)^sep`, a completion datum `D` at `Q` (`PlaceCompletionDatum`), a prime `ℓ`
with `(ℓ : K(C)) ≠ 0`, a finite field `Λ`, a lisse `ℓ`-adic sheaf `F` on `U` and an étale sheaf
`F₀` of `Λ`-modules on `U` with `IsLatticeReduction Λ U ℓ F F₀`,
`torsionCompletionSwan Λ F₀ D = completionSwan U ℓ F D`.

## Coordinates (section `Coordinates`)

General statements about a representation `ρ` of a group `G` on a vector space `V` over a field
`k` with a basis `b : Basis (Fin n) k V`:

- `finrank_fixedVectors_eq_finrank_fixedSpace`: if `ρ g` has matrix `(A g).map ψ` in `b`, for a
  monoid homomorphism `A : G →* Matrix (Fin n) (Fin n) R` and a ring homomorphism `ψ : R →+* k`,
  then for every subgroup `H` the vectors fixed by `H` (`fixedVectors ρ H`) have the dimension of
  the fixed space `Langlands.FiniteMatrixGroup.fixedSpace ψ (H.map A.toHomUnits)` of the matrix
  group `A(H)`. Proof: the coordinate isomorphism `b.equivFun` maps the first onto the second
  (`LinearMap.toMatrix_mulVec_repr`).
- `matrixHomOfToMatrix`: if `ψ` is injective, a map `A : G → Matrix (Fin n) (Fin n) R` whose
  images under `ψ` are the matrices of `ρ` in `b` is a monoid homomorphism (`toMatrix` is
  multiplicative and `Matrix.map ψ` is injective).
- `toMatrix_basis_map`: if a linear equivalence `e : V ≃ V'` intertwines `f` and `f'`, the
  matrix of `f'` in the basis `b.map e` is the matrix of `f` in `b`.

## The proof of `latticeReductionSwan`

1. *`ℓ` is invertible in the residue field of `κ((t))`.* The hypothesis `(ℓ : K(C)) ≠ 0` passes
   to `K_Q = placeDecompositionField C W Q` (a field extension), to `κ((t))` through the
   embedding `D.ι₀`, to `κ` and to the residue field `𝓀[κ((t))]`
   (`Langlands.LocalField.Laurent.residueEquiv`).
2. *Matrices.* `IsLatticeReduction` gives a finite extension `E` of `ℚ_ℓ`, a ring homomorphism
   `φ : 𝒪_E → Λ`, bases `b` of `genericMonodromy C U ℓ F` and `b₀` of
   `torsionGenericMonodromy Λ U F₀` indexed by `Fin n`, and matrices `A g` over `𝒪_E` with
   `ρ_F(g) = ψ₁(A g)` in `b` and `ρ_{F₀}(g) = φ(A g)` in `b₀`, where `ψ₁ : 𝒪_E → ℚ̄_ℓ` is the
   (injective) inclusion. By `matrixHomOfToMatrix`, `A` is a monoid homomorphism `Am`.
3. *Restriction to the decomposition group.* Let
   `r = AlgEquiv.restrictScalars K(C) : Gal(K(C)^sep/K_Q) →* Gal(K(C)^sep/K(C))`. The local
   Galois module of `F₀` is the generic one restricted along `r`
   (`torsionBoundaryModuleAddEquiv` and `torsionBoundaryModuleAddEquiv_ρ` of
   `Langlands.Correspondence.Laumon.TorsionBoundaryRestriction`), and the boundary monodromy
   `boundaryMonodromy C U ℓ W F Q` of `F` is the generic monodromy restricted along `r`
   (`boundaryMonodromyRestrictionEquiv`). Transporting `b` along the latter gives a basis `b'`
   of the boundary monodromy in which `h` acts by `ψ₁(Am (r h))` (`toMatrix_basis_map`), so the
   boundary monodromy has dimension `n`.
4. *Swan conductor of `F` as an integral.* `completionSwan U ℓ F D` is `ladicSwan` of the
   boundary monodromy along `f = D.φ⁻¹ : Gal(K(C)^sep/K_Q) → Gal(κ((t))^sep/κ((t)))`.
   `ladicSwan_eq_integral` (`Langlands.Correspondence.Laumon.LadicSwanIntegral`) rewrites it as
   `∫_{v > 0} (n - dim V^{G^v}) dv` with `V^{G^v}` the vectors fixed by
   `(G^v).comap f`. Its hypotheses: `f` is a homeomorphism, hence an embedding, and is surjective,
   so its range contains wild inertia; the boundary monodromy is continuous and has a finite model
   (`isLadicContinuous_fieldMonodromyRepresentation`,
   `isLadicDefinedOverFiniteExtension_fieldMonodromyRepresentation`, with
   `fieldGaloisToAut_isHomeomorph`). `torsionCompletionSwan Λ F₀ D` is by definition
   `∫_{v > 0} log_{|Λ|}(|M| / |M^{G^v}|) dv` for the local Galois module `M` of `F₀`. It
   suffices to compare the integrands for each `v > 0` (`setIntegral_congr_fun`).
5. *The finite `p`-group `S`.* Fix `v > 0`, let `H' = (G^v).comap f` and let `S` be the image of
   `H'` in the units of `Matrix (Fin n) (Fin n) 𝒪_E` under `Am ∘ r`. `S` is finite: its image
   under the injective map `s ↦ ψ₁(s)` consists of matrices in `b'` of the operators by which
   `H'` acts on the boundary monodromy, a finite set by `finite_image_upper`. Every element of
   `S` has order a power of `p = ringChar 𝓀[κ((t))]`: by `exists_pow_eq_one_of_mem_upper`,
   `h ∈ H'` acts on the boundary monodromy with `p`-power order, so `ψ₁(Am (r h))` and hence
   `Am (r h)` have `p`-power order. So `S` is a `p`-group and `|S| = p^k`
   (`IsPGroup.iff_card`).
6. *`|S|` is invertible in `ℚ̄_ℓ` and in `Λ`.* `ℚ̄_ℓ` has characteristic `0`. Since `ℓ ≠ 0` in
   the residue field of characteristic `p`, `ℓ ≠ p` and `p` is a unit of `ℤ_ℓ`
   (`PadicInt.norm_natCast_eq_one_iff`), hence of `𝒪_E` (`PadicAlgCl.integersPadicIntHom`) and of
   `Λ` (through `φ`); so `|S| = p^k ≠ 0` in `Λ`.
7. *Equal dimensions of invariants.* By `finrank_fixedVectors_eq_finrank_fixedSpace`,
   `dim V^{G^v} = dim fixedSpace ψ₁ S` (basis `b'`) and the vectors of
   `torsionGenericMonodromy Λ U F₀` fixed by `r(H')` have dimension `dim fixedSpace φ S`
   (basis `b₀`). By `Langlands.FiniteMatrixGroup.finrank_fixedSpace_eq` (with `ψ₁` injective,
   `S` finite and `|S|` nonzero in both fields) the two fixed spaces have the same dimension
   `d`.
8. *The integrands agree.* `torsionBoundaryModuleAddEquiv` maps `M^{G^v}` bijectively onto the
   vectors of the generic module fixed by `r(H')`, using that `D.φ` and `f` are inverse. Counting
   elements of finite-dimensional `Λ`-vector spaces (`Module.natCard_eq_pow_finrank`),
   `|M| = |Λ|^n` and `|M^{G^v}| = |Λ|^d`, so `log_{|Λ|}(|M| / |M^{G^v}|) = n - d`
   (`Real.logb_div`, `Real.logb_pow`, `Real.logb_self_eq_one`), the integrand on the `ℓ`-adic
   side.

The theorem is elaborated with `maxHeartbeats 5000000` (and `synthInstance.maxHeartbeats
400000`, as in the statement). After the facts the proof needs about the transported basis `b'`,
the equivalence `eL`, the homomorphisms `Am`, `ψ₁`, `r` and `f` are recorded, these local
definitions are made opaque with `clear_value`, so that unification does not unfold them.

## Origin

The argument is the one sketched in the docstring of `LatticeReductionSwanStatement`. Laumon
1987, Lemme (2.1.2.2), p. 152: wild inertia, a pro-`p` group, acts on an `ℓ`-adic
representation through a finite quotient, so for `v > 0` the group `G^v` acts on a stable
lattice `T` through a finite `p`-group, `p ≠ ℓ`. The invariants of a finite group of order
invertible in both fields have the same dimension over `ℚ̄_ℓ` and over `Λ` (the averaging
projector `|S|⁻¹ Σ_{s ∈ S} s` over `𝒪_E`; the Library's proof
`Langlands.FiniteMatrixGroup.finrank_fixedSpace_eq` compares characteristic polynomials of
`Σ_{s ∈ S} s` instead). Laumon's Swan conductor `s(V) = Σ_λ λ · dim V_λ` ((2.1.2.5), p. 152) is
`∫_0^∞ codim V^{G^v} dv` (`ladicSwan_eq_integral`), the form in which `torsionCompletionSwan`
defines the Swan conductor of `F₀`.
