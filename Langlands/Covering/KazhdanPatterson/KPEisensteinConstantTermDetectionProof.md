# Detection by the Borel constant term for Kazhdan–Patterson Eisenstein jets

`Langlands.KazhdanPatterson.kpEisensteinConstantTermDetection` proves
`KPEisensteinConstantTermDetectionStatement.{u, w}` for smooth inducing sections of finite level.

`KPEisensteinConstantTermDetectionStatement` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleReduction`) concerns the
continued Kazhdan–Patterson Eisenstein series `Eis ν f` on a finite central extension of
`GL_r(𝔸_K)`. Let `G` be a holomorphic regularization of `d(ν) · Eis ν f` on an open set `W`
whose derivatives `∂ⁱ_e G ν` along complex lines are smooth metaplectic forms. For every `ν ∈ W`,
direction `e`, `N : ℕ` and coefficients `b : ℕ → ℂ`, the identity
`∑ i < N, b i · CT(∂ⁱ_e G ν) = 0` for the Borel constant term `CT` implies
`∑ i < N, b i · ∂ⁱ_e G ν = 0` pointwise.

`KPEisensteinJetCuspidalComponentStatement` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction`) says that, under
the same hypotheses, each jet `∂ʲ_e G ν` has vanishing cuspidal component
(`KPHasVanishingCuspidalComponent`) along every standard block parabolic subgroup other than the
Borel subgroup.

## Proof

We first prove `kpEisensteinJetCuspidalComponent`. In rank zero there is only one
block shape, so the non-Borel condition is impossible. In positive rank let `B` be
the inverse image on the cover of the standard archimedean compact subgroup embedded
with trivial finite component. Properness of the projection gives compactness of `B`.
Equip it with Haar probability measure. By `kpCompactAverageCuspidalComponent` it
suffices to prove vanishing for the averages

`Aₐ φ(g) = ∫ k ∈ B, a(k) φ(gk) dk`

of the jet, for every continuous weight `a` whose left translates span a
finite-dimensional space. This criterion applies to the original smooth jet.

For each such weight, `kpCompactAverageEisensteinEvaluation` gives an inducing section
`Aₐ f`, commutation of continued evaluation with `Aₐ` on the common domain `U`,
and local uniform bounds for the regularization along compact orbits. Thus
`d(ν) · Eis ν (Aₐ f) = Aₐ (G ν)` on `W ∩ U`. The bounds allow `compactAverageLineJet`
to prove holomorphy on `W` and identify each line jet of this average with the
average of the corresponding jet of `G`. By `kpCompactAverage_moderateGrowth`
these jets are continuous and of moderate growth.

The finite span condition passes from continuous weights to their underlying functions
by the linear forgetful map. Consequently `Aₐ f` is finite under the archimedean
compact subgroup, and `kpCoverFrechetContinuationKFiniteReduction` applied to
`coverEisensteinMeromorphicContinuation` gives Fréchet continuation for this section.
Now `kpEisensteinModerateJetCuspidalComponent` uses this continuation and chamber
vanishing (`kpEisensteinSeriesCuspidalComponent`) to give vanishing for every
jet of `Aₐ G`. This proves the required vanishing for all the averages.

`kpEisensteinConstantTermDetection_of_inputs` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction`) derives the target
from `KPBorelCuspidalSupportDetectionStatement` and `KPEisensteinJetCuspidalComponentStatement`.
The first of these is proved in the Library by `kpBorelCuspidalSupportDetection` (module
`Langlands.Covering.KazhdanPatterson.KPBorelCuspidalSupportDetectionProof`), the cover analogue
of Mœglin–Waldspurger, Proposition I.3.4 (pp. 45–46).
The helper `kpEisensteinConstantTermDetection_of_jetCuspidalComponent` supplies
this first input, and `kpEisensteinConstantTermDetection` supplies the second
with `kpEisensteinJetCuspidalComponent`.
