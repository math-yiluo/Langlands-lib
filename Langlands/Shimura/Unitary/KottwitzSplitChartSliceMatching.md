# Matching of slice orbital integrals on one factor of a split chart

Let `C` be continuous cyclic coordinates on the factor `R = K_w ⊗[ℚ_p] L` of a split chart, with
field factor `L'`, let `y ∈ GL_n(K_w)` be semisimple with commutant `O[y]`, and let `z ∈ GL_n(R)`
have ordered product `ẑ ∈ GL_n(L')` with semisimple cyclic norm and fixed algebra `S[z]` (module
`KottwitzSplitChartFieldSliceIntegral`).

## Main declarations

- `isSemisimpleMatrix_of_isRegularSemisimple`: a matrix with separable characteristic polynomial
  is semisimple.
- `fieldFixedAlgebra_isTopologicalRing`, `commutant_isTopologicalRing`: the subspace topologies
  make `S[z]` and `O[y]` topological rings.
- `commutantUnitEmbedding y`: the inclusion `O[y]ˣ → GL_n(K_w)`.
- `exists_sliceOrbitalMatching` (**matching of slice orbital integrals**): let `φ` on `GL_n(R)`
  and `f` on `GL_n(K_w)` concord for ambient measures `μH`, `μG` (`AreConcordant`), and let `μA`,
  `μB` be Haar measures on `O[y]ˣ` and `S[z]ˣ`. There are open neighbourhoods `V_A`, `V_B` of `0` in
  `O[y]` and `S[z]` and test functions `b_A`, `b_B` on them, slice descents of `f` and `φ`
  (`HasOrdinarySliceIntegralDescent`, `HasFieldSliceIntegralDescent`), such that for all units
  `u_A`, `u_B` with `u_A - 1 ∈ V_A`, `u_B - 1 ∈ V_B` and every `g ∈ GL_n(L')` conjugating the
  cyclic norm of `u_B ẑ` to the regular semisimple `u_A y`: whenever right Haar measures on the
  centralizers of `u_A - 1` and `u_B - 1` correspond under `c ↦ g⁻¹ c g` and scalar extension, and
  the quotient measures are compatible with `μA`, `μB` and give convergent orbital integrals, the
  orbital integral of `b_A` at `u_A - 1` equals that of `b_B` at `u_B - 1`.

## Proofs

The two descents (`exists_ordinarySliceIntegralDescent`, `exists_fieldSliceIntegralDescent`)
give `V_A`, `b_A`, `V_B`, `b_B`. At matched slice points, they turn the orbital integrals of `b_A`
and `b_B` into the orbital integral of `f` at `γ = u_A y` and the twisted orbital integral of `φ`
at the slice point `z'`, for centralizer measures `μγ` and `μJ` whose images are those of the
given measures. The centralizer measures are associated: the first coordinate identifies the
twisted centralizer of `z'` with the `τ`-centralizer of `u_B ẑ` (`fieldCentralizerEquiv`), and the
correspondence of the given measures under `g` and scalar extension gives, through
`IsAssociatedMeasure.of_cyclicProduct` (module `CyclicProductAssociatedMeasureLift`), that `μJ`
and `μγ` are associated for the cyclic norm of length `l = (m + 1) · deg τ`. Since `γ` is regular
semisimple and the norm of `z'` is conjugate to it, the concordance hypothesis gives the equality
of the two orbital integrals.

## Origin

The matching of orbital integrals at regular semisimple elements is the defining property of
concordant functions (base change transfer for `GL_n`: J. Arthur and L. Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §3); here it is
transported to the commutants near a semisimple element by descent.
