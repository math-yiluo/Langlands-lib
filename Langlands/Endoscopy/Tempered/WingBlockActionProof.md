# Proof of the paired action on the connected wing

`Langlands.Endoscopy.Tempered.wingBlockAction` proves
`Langlands.Endoscopy.Tempered.WingBlockActionStatement`.

**Chart and lifts.** Choose the continuous wing chart $e$ from
`evenLeviTopologyStatement`. The criterion that a signed block permutation
$D$ admits a wing lift exactly when its weighted parity vanishes is the
wing clause of `evenSignedLift`.

**Cycle coordinates.** Apply `signedCycleModels` (the proof of
`SignedCycleModelsStatement`) to the block widths of `c.finish`, the
permutation, sizes and signs of $D$, and the general linear groups
$\mathrm{GL}_n(F)$ with their pinned involutions
`glTwistContinuous σ n` for $\sigma = 1$; these are involutive by
`glTwist_glTwist`. This yields the cycle coordinates $C$, the degrees $n_i$,
the regrouping chart $\beta$, the cycle actions $\theta_i$, the width casts
$b_{0,i}$ and all the combinatorial clauses of the statement. The cycle rule
of `signedCycleModels` is written with `flipBy`; it agrees pointwise with
the accumulated `cycleTwist` by the two cases on the cycle sign.

**Degree bounds.** For each cycle take its first position. Since $m>0$,
the first clause of `glCycleSource` gives a proper Levi $M_i$ of the index
`Index.splitEven (m + 1)` whose list of blocks is the single width $n_i$.
The second clause of `Classification.standardDescent` bounds every block
of a proper Levi by the degree $2(m+1)$, so $n_i < 2(m+1)$. Positivity is
`c.finish.width_pos`. This uses $m>0$ even when the width is one.

**Inducing model.** The private lemma `wingChart_eq` compares the
homomorphism in `IsWingInducingModel` with the chosen chart: surjectivity of
`Comparison.coordEquiv` reduces equality of matrices to the two identical
entry formulas of `IsWingLeviProduct` and `IsEvenWingChart`. Thus the
equivalence in the inducing model transports back along $e^{-1}$ to an
equivalence of $\pi$ with the external product of the $\rho_k$ pulled back
along $e^{-1}$. The lift identity gives $e^{-1} w_{\mathrm{Levi}} = D\, e^{-1}$,
so $A$ supplies the fixedness hypothesis of `signedCycleModels`, and
temperedness gives admissibility of the original factors. We obtain the
equivalence $b$, the admissible irreducible repeated products and the
first-slot extensions.

**Whittaker lines.** The rank clause of `signedCycleModels` transports the
dimension of the first-slot functional space back to the original block.
The private lemma `wingLine` writes the positive degree as a successor,
identifies the entrywise and standard characters
(`entrywiseCharacter_eq_standardCharacter`) and applies
`RankinSelberg.analyticTemperedWhittakerType` to compute dimension one.

**Cycle matches.** Composition of pushforwards gives the Haar measure formula
$\nu_*\alpha = \prod_i \mu_i$ from the hypothesis on $e^{-1}$ and the measure
clause of `signedCycleModels`. The character axes follow from
`preservesCharacter_glTwist` with identity coefficient automorphism. Choose a
generator of each first-slot Whittaker line and apply the second clause of
`glCycleSource` to the corresponding proper Levi, with the hypothesis ECR1
for smaller tempered keys and the single-block character source. The result
is an `IsGLCycle` structure whose match relation is `CycleMatch` for the
chosen measure and number of positions.

**Transfer.** For every lift of $D$ the same $\alpha$ intertwines the Levi
action with the cycle actions. Restricting to one coordinate shows that each
$\theta_i$ is continuous; evaluating at the last coordinate on diagonal
tuples shows that the wrap twist is continuous. Now `cycleFactorTransfer`
realizes each cycle match by a target test function with the required
orbital sums and character value. For **any** lift and paired equivalence,
`leviProductTransfer`, applied with a single summand on the inducing side,
turns the paired identity into the product of these values on every pure
tensor of test functions. This is exactly the trace hypothesis of
`wingGenericAction`.

**Conclusion.** The conclusions of `wingGenericAction` give the tensor
formula for $A$ in the model $b$, the uniqueness of the Levi automorphism and
operator for any other paired lift, fixedness of the inducing Whittaker
functionals, and `FixesGeneric` under the induced Whittaker and Jacquet
hypotheses.
