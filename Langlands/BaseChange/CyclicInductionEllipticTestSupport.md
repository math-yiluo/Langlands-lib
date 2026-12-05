# Support sets for elliptic test functions of cyclic automorphic induction

Lean module: `Langlands.BaseChange.CyclicInductionEllipticTestSupport`. It collects the auxiliary
results used by the proof of `CyclicInductionSupercuspidalEllipticTestStatement` (module
`Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTest`). The support locus is
Galois-stable, and it is open for nonarchimedean local fields with `F` of characteristic zero
and `E` carrying the `F`-module topology. The module also transports character functions
under the entrywise Galois action.

Throughout, `E/F` is an extension of fields, `b` a basis of `E` over `F` indexed by `Fin d`, and
`ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)` the embedding defined by `b`.

## Contents

* `isProjectivelyStronglyRegular_of_trace_ne_zero`: a regular semisimple `g ∈ GL_n(K)` with
  `tr g ≠ 0` satisfies `IsProjectivelyStronglyRegular g`. If `x g x⁻¹ = z g` over an algebraic
  closure, taking traces gives `tr g = z · tr g`, so `z = 1`. This is the second consequence
  listed under `IsProjectivelyStronglyRegular` on the page of
  `Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTestStatement`.
* `continuous_trace_val` gives continuity of the trace `GL_n(K) → K` for a field `K` whose
  topology makes it a topological ring.
* `ellipticTestLocus b m`: the set of `h ∈ GL_m(E)` such that `ι h` is regular elliptic,
  `tr h ≠ 0` and `tr (ι h) ≠ 0`. This is the set `V` of the proof sketch on the statement page.
* `properties_of_mem_ellipticTestLocus`: for `σ` generating a cyclic extension of degree `d`
  (`IsCyclicAlgebra σ d`), every `h ∈ ellipticTestLocus b m` is regular elliptic and projectively
  strongly regular, and so is `ι h`. Regular ellipticity of `h` comes from that of `ι h` by
  `isRegularElliptic_restrictionEmbedding_iff` (Henniart–Herb 3.10); the projective conditions
  come from the nonzero traces.
* `entrywiseAut_mem_ellipticTestLocus`: the set is stable under the entrywise action of every
  `τ ∈ Gal(E/F)`. Indeed `ι (τ h)` is conjugate to `ι h` by `restrictionGaloisUnit b τ m`
  (`restrictionEmbedding_entrywiseAut`), so it is regular elliptic with the same trace, and
  `tr (τ h) = τ (tr h)`.
* `isOpen_ellipticTestLocus` assumes nonarchimedean local fields `F` and `E`, with `F` of
  characteristic zero and `E` a finite `F`-module carrying the module topology. The locus
  is the intersection of the preimage under the continuous map `ι` of the open regular
  elliptic set (`isOpen_regularElliptic`) with the two sets where the continuous traces
  are nonzero.
* `eventually_nhdsNE_zero_notMem_of_finite`: in a nonarchimedean local field, the points near
  `0` and different from `0` avoid any given finite set.
* `exists_mem_ellipticTestLocus` uses the same local field and topology hypotheses and assumes
  that `E/F` is cyclic of degree `d` (`IsCyclicAlgebra σ d`) and `0 < m`. Every neighbourhood
  `N` of a regular elliptic element of `GL_m(E)` meets `ellipticTestLocus b m`. By
  `exists_mem_regularElliptic_restrictionRegular` (module
  `Langlands.BaseChange.CyclicInductionRegularDensity`) there is a regular elliptic `h₀` in the
  interior of `N` with `ι h₀` regular semisimple, hence regular elliptic. For `s ∈ F`, the
  matrix `h₀ + s · 1` satisfies `ι (h₀ + s · 1) = ι h₀ + s · 1`, so for `s` small it lies in
  `N` and has regular elliptic image. Its trace `tr h₀ + m s` and the trace
  `tr (ι h₀) + m d s` of its image vanish only for finitely many `s` (at most one each), as `F`
  has characteristic zero; the proof takes `s ≠ 0` small and outside these finite sets. This is the
  scalar-shift argument of step 2 of the proof sketch on the statement page.
* `IsCharacterFunction.comp_entrywiseAut` assumes that `F` is a field equipped with a topology,
  `E` is a nonarchimedean local field carrying the `F`-module topology, and `GL_m(E)` is Hausdorff,
  locally compact and totally disconnected. For `s ∈ Gal(E/F)` acting entrywise and
  admissible representations `τ` and `τ ∘ s`, a character function `Θ` of `τ` gives the
  character function `x ↦ Θ (s x)` of `τ ∘ s`. The entrywise action is a topological
  group automorphism (`TwistedVanDijk.entrywiseContinuousAut`) preserving every Haar measure
  (`TwistedVanDijk.map_entrywiseAut_eq`); the trace transforms by
  `Character.distribution_comp_automorphism`, the integral by change of variables, and local
  integrability is preserved by `locallyIntegrable_map_homeomorph`.

## Source

G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192: 3.10 (printed p. 144) for ellipticity in `GL_m(E)`
and in `GL_{md}(F)`, and 7.2 (v), 7.3 (v) (printed pp. 162–164) for the projective conditions.
