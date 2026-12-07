# Finite-dimensional stable subspaces in admissible representations

The declarations are in `Langlands.Archimedean`, module
`Langlands.Representation.Archimedean.AdmissibleStableFinite`.

Throughout, `K` is a topological group and `ρ : Representation ℂ K V` a representation on a
complex vector space `V`.

## Declarations

- `subInclusion S`: for a finite-dimensional subrepresentation `S` of `ρ`, the map
  `(Fin d → ℂ) →ₗ[ℂ] V` (with `d = finrank ℂ S`) that sends a coordinate vector to the
  corresponding element of `S` in the basis `Module.finBasis ℂ S`, followed by the inclusion of
  `S` in `V`. It is an element of `gkIntertwiners ρ d (KFiniteDual.subMatrix S)`: it intertwines
  the matrices of `S` in that basis with `ρ`. The intertwining identity is
  `KFiniteDual.equivFun_symm_coordRep`.
- `subInclusion_apply S s`: `subInclusion S` sends the coordinate vector of `s ∈ S` to `s`.
- `exists_finiteDimensional_stable_of_admissible ρ hadm hfin hcont T hT v`: assume
  - `hadm : IsAdmissibleGKModule ρ`: for every `d` and every continuous homomorphism
    `τ : K →* Matrix (Fin d) (Fin d) ℂ`, the space `gkIntertwiners ρ d τ` of linear maps
    `Φ : (Fin d → ℂ) → V` with `Φ (τ k x) = ρ k (Φ x)` is finite-dimensional;
  - `hfin`: every vector is `K`-finite (its orbit span is finite-dimensional);
  - `hcont`: every matrix coefficient `k ↦ ℓ (ρ k w)`, with `ℓ` a linear functional, is
    continuous;
  - `T : Module.End ℂ V` commutes with every `ρ k` (`T * ρ k = ρ k * T`).

  Then every `v : V` lies in a finite-dimensional subspace `U` with `T u ∈ U` for all `u ∈ U`.

## Proof

Let `S` be the orbit span of `v` (`FiniteVectors.orbitSubrepresentation ρ v`), which is
finite-dimensional by `hfin`, let `τ = KFiniteDual.subMatrix S` be its matrices in the chosen
basis, continuous by `KFiniteDual.continuous_subMatrix` and `hcont`, and let
`H = gkIntertwiners ρ d τ`, finite-dimensional by `hadm`. Take for `U` the range of
`KFiniteDual.evalSum H`, the map `(Φ_i)_i ↦ ∑_i Φ_i (e_i)` on `Fin d → H`; it is
finite-dimensional because its domain is, and it contains `Φ x` for every `Φ ∈ H` and every `x`
(`KFiniteDual.apply_mem_range_evalSum`).

- `v ∈ U`: `v = subInclusion S x` for `x` the coordinate vector of `v` in `S`.
- `U` is `T`-stable: since `T` commutes with `ρ`, `T ∘ Φ ∈ H` whenever `Φ ∈ H`, so
  `T (∑_i Φ_i (e_i)) = ∑_i (T ∘ Φ_i) (e_i) ∈ U`.

## Origin

The result is internal to the Library. It is the standard observation that in an admissible
representation the `τ`-isotypic part, for the finitely many `K`-types `τ` occurring in the orbit
span of `v`, is finite-dimensional and stable under every operator commuting with `K`; here that
part is replaced by the sum of the ranges of all intertwiners from the matrix representation of
the orbit span, which avoids any decomposition into irreducible `K`-types. It is used for
operators such as the image of a `K`-invariant element of the universal enveloping algebra,
which then satisfies a polynomial equation on `U`.
