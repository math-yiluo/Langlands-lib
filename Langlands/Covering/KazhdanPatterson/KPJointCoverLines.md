# Continuous spectral data for the covering period

Let $U$ be the unitary identification from a `CoverPeriodModel` with quotient measure $\tau$. Write $Q$ for the orthogonal projection onto `jointCoverContinuous`, the genuine part perpendicular to the discrete spectrum. Write $J$ for the convolution operator of the initial test. Use the cutoffs $D_r$ obtained by inverse image of the ordinary cutoffs $B_r$ under `periodProjection`.

`CoverPeriodModel.ContinuousLineData` packages the following analytic hypotheses for this model and these cutoffs.

* A countable family of unitary lines and transforms $L_1,L_2$ from the quotient to the direct sum of their $L^2(\mathbb R)$ spaces satisfy $JQU=U L_1^* L_2$.
* The synthesis map $U L_1^*$ satisfies `TameLineSynthesis` with the residue cardinalities of the finite completions outside $V$.
* The transforms have local rows square integrable over each $D_r$. Their mixed product has a jointly measurable representative up to null sets on each cutoff, with the second row multiplied by the conjugate of the first.
* There is an integrable exterior density. For all sufficiently large $r$, almost every spectral parameter and all indices, the integral of the mixed product on $D_r$ plus the integral of the exterior density on its complement is the sum of an affine function of $r$ and the paired pole term $\pi\,\mathrm{pairedPole}(c_i,d_i)(r/\pi,t)$. The two numerators meet `IsPoleNumerator`, agree at zero, and the parameter pair at zero is a Hecke pair whenever the common value is nonzero.

These are internal hypotheses taken from the factorization in `KPJointLineGenerators` and the truncation formula in `KPJointLineTruncation`. The module proves their consequences without asserting existence of these data.

`ContinuousLineData.scaled` proves the full family of normalized operator identities. Indeed `jointTameOperator` is a product in list order, so `tame_append` follows by mapping and taking products over concatenated lists. `TameLineSynthesis.factor` then applies with $JQ$ in place of its initial operator.

`ContinuousLineData.spectralAsymptotic` assumes a `JointCoverPresentation`, anti-genuineness of the initial test and the integral formula for $J$. It uses the projection measure hypothesis, compact measurable ordinary cutoffs and vanishing omitted ordinary volume. Measure preservation gives vanishing omitted covering volume and `finiteVolume` supplies finiteness. A countable cell system therefore permits `ScaledLineRows.spectralAsymptotic` with the nonzero `jointMomentScale`. The constant $z$ of the presentation multiplies that asymptotic, even if $z=0$. Finally `spectralAsymptotic_of_continuous` restores the genuine discrete contribution. The resulting asymptotic is for the full covering period multiplied by `jointMomentScale` times $z$, with the discrete term specified by the presentation.
