# Proof of `AdmissibleFiniteVectorsSmoothStatement`

Module: `Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof`.

`admissibleFiniteVectorsSmooth : AdmissibleFiniteVectorsSmoothStatement` proves the statement
of `Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmooth` in full: for every
linear real reductive group `R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact` and
every Fréchet representation `π` of `G` on `V` admissible for `K`, (i) `K`-finite vectors are
smooth and the Harish-Chandra space is `V_K`; and for every Harish-Chandra module `(ρ, dπ)` of
`π`, with `ι` the inclusion of the Harish-Chandra space into `V`, (ii) `π` is topologically
irreducible exactly when `(ρ, dπ)` is irreducible, and (iii) closed `G`-invariant subspaces
and `(𝔤_ℂ, K)`-submodules correspond.

Sources: Knapp, *Representation Theory of Semisimple Groups* (1986), Proposition 8.5
(printed p. 208), Theorem 8.7 (pp. 210–211), Theorem 8.9 and Corollaries 8.10–8.11
(p. 212); Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed. (2000), 0.2.4 (p. 3) for (i). Knapp works with a linear connected
reductive group and an admissible representation on a Hilbert space: `K` acts by unitary
operators and every `K`-type occurs with finite multiplicity (p. 207). His Theorem 8.7 is
for a `K`-finite acted-on vector, and he derives its polynomial relation in the Casimir
operator from admissibility ((8.11)). The proof here uses neither connectedness, nor
unitarity, nor a Hilbert space structure.

## Where the parts are proved

- (i): `kFiniteVectors_le_smoothVectorsFrechet` and `harishChandraSpace_eq_kFiniteVectors`
  (`Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth`), via Gårding vectors and
  averaging over `K`.
- (iii), closed `W`: `ι⁻¹ W` is a `(𝔤_ℂ, K)`-submodule (`harishChandra_comap_invariant`),
  and `topologicalClosure_map_comap_harishChandraSpace` (this module) shows that the closure of
  `ι (ι⁻¹ W) = W ∩ V_K` is `W`: by (i) the Harish-Chandra space is `V_K`, and
  `topologicalClosure_inf_kFiniteVectors` is the density of `K`-finite vectors in `W`.
- (iii), submodule `U`: the closure of `ι U` is `G`-invariant (`topologicalClosure_map_invariant`
  of `Langlands.Representation.RealReductive.HarishChandraClosure`, which rests on the
  analyticity result `analyticAt_matrixCoeff_exp` of
  `Langlands.Representation.RealReductive.KFiniteAnalytic`), and
  `topologicalClosure_map_comap_eq` (this module) shows `ι⁻¹(closure (ι U)) = U`: `ι U` is a
  `K`-stable space of `K`-finite vectors (`ρ k x = π(k) x`), so
  `topologicalClosure_inf_kFiniteVectors_of_le` gives `closure(ι U) ∩ V_K = ι U`, and every
  vector of the Harish-Chandra space is `K`-finite.
- (ii): `isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule` (this module). The
  Harish-Chandra space is dense (`topologicalClosure_inf_kFiniteVectors` with `W = V`), and the
  closure of `0` is `0` since `V` is Hausdorff.
  - If `π` is irreducible: `V ≠ 0`, so the dense Harish-Chandra space is nonzero. For a
    `(𝔤_ℂ, K)`-submodule `U`, the closure of `ι U` is closed and `G`-invariant, hence `0` or
    `V`, and `U = ι⁻¹(closure (ι U))` is `0` or everything.
  - If `(ρ, dπ)` is irreducible: `V` is nontrivial as it contains the nontrivial Harish-Chandra
    space. For a closed `G`-invariant `W`, `ι⁻¹ W` is a `(𝔤_ℂ, K)`-submodule, hence `0` or
    everything, and `W = closure(ι(ι⁻¹ W))` is the closure of `0` or of the Harish-Chandra
    space, that is `0` or `V`.

## Modules of the proof

- `Langlands.Analysis.LocallyConvexWeakIntegral`: weak integrals in complete locally convex
  spaces.
- `Langlands.Analysis.CompactGroupAverage`: averages over a compact group, admissibility and
  density of `K`-finite vectors.
- `Langlands.Analysis.GardingVectors`: Gårding vectors and derivatives of their `K`-averages.
- `Langlands.Analysis.ContinuousPartials`: smoothness from continuous partial derivatives.
- `Langlands.Representation.RealReductive.ProductExpChart`: products of one-parameter
  subgroups and partial derivatives of matrix coefficients along them.
- `Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth`: part (i), density and
  recovery of `K`-finite subspaces, `(𝔤_ℂ, K)`-stability of `ι⁻¹ W`.
- `Langlands.Representation.RealReductive.KFiniteLaplacian`: the `K`-invariant Laplacian and
  its polynomial relations on the Harish-Chandra module.
- `Langlands.Representation.RealReductive.KFiniteAnalytic`: real analyticity of
  `t ↦ F(π(exp tX) u)`.
- `Langlands.Representation.RealReductive.HarishChandraClosure`: `G`-invariance of closures of
  `(𝔤_ℂ, K)`-submodules.

Elliptic regularity is `Langlands.Analysis.VectorFieldWordAnalyticity`, the Hahn–Banach
criterion for closures is `Langlands.Analysis.ComplexSubmoduleClosure`, and the Cartan
decomposition is `Langlands.Representation.RealReductive.CartanDecompositionProof`.
