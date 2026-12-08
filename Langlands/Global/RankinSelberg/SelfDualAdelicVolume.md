# The product of self-dual local measures on an adelic fundamental domain

The lemma takes self-dual Haar measures `μ v` for the finite components of `ψ` in the
completion topology. It gives the normalization hypothesis of `RectangleTate.scalar_eq_one`.

1. `ψf v = ofCanonicalCharacter v (ψv v)` reads `ψv v` in the topology of `topologicalData v`.
   It is a finite component of `ψ` by the hypothesis on `ψv v`. Write
   `ν v = (μ v).val.measure` for `v ∈ S`.
2. For `v ∉ S`, `FiniteAdditiveSupport ψ S` gives a canonical component `ψz` of
   conductor `0`. It has the same values as `ψv v`, since both are restrictions of `ψ`. So
   `additiveConductor_congr` with `topologicalData_eq_canonicalTopologicalData` gives conductor
   `0` for `ψf v`. Hence the conductors form a finitely supported vector `n`
   (`Finsupp.onFinset S`) with support in `S`.
3. The Library's
   `Hecke.mixedGaussianConst_mul_covolume_mul_prod_latticeMass` takes the product formula
   `additiveProductFormula_of_global ψ hdiag ψf hf aR haR aC haC`, the vector `n`, the measures
   `μ`, `m = 0` and the set `S`. It gives
   `mixedGaussianConst aR aC · covol(idealLattice F (latticeIdeal 0)) · ∏_(v ∈ S) latticeMass_v(0) = 1`.
   Here `latticeMass_v(0) = (μ v)(L_v(0)).toReal`, and `L_v(0) = 𝒪_v` by
   `Hecke.mem_additiveLattice_zero_iff`, so `latticeMass_v(0) = (ν v (𝒪_v)).toReal`. This mass
   is finite because `𝒪_v` is compact.
4. By `archVolume` and step 3,
   `λ(archDomain F) · ∏_(v ∈ S) ν v (𝒪_v) = ofReal(1) = 1`. Here λ is the product of the
   archimedean self-dual measures (`ENNReal.ofReal_mul`, `ENNReal.ofReal_prod_of_nonneg`,
   `Finset.prod_coe_sort`).
