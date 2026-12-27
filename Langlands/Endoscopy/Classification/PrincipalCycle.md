# The trace of a principal induction with exchanged blocks

`PrincipalData.Cycle` describes a normalized parabolic presentation relating two principal data of one packet table. In Levi coordinates the outside blocks have a common second-countable group $X$ and representation $\rho$. Identifying the second copy by the duality twist puts the involution in the form of a transposition on the two copies and the specified twist on the remaining principal group. The extension on the Levi acts by tensor permutation on the two equal factors and by the given extension on the remaining factor.

The model includes the evaluation maps of `ParabolicChart.InducedModel`, with their covariance, fullness and compatibility with the **given** upper principal extension. It also specifies the Iwasawa measure comparison, multiplicativity of the half modulus, agreement of the two Levi inclusions, and involutivity at the upper key. An application must justify the model and these normalizations.

`Cycle.Expansion` records a finite sum of external products of two tests on $X$ and one on the remaining group. `Expansion.exists_test` first splits the product into the outside pair and the remaining group, then uses `SchwartzBruhat.span_piTensor` on the pair. Scalar coefficients can be absorbed in the remaining test. `Expansion.contract` replaces the two tests of each pair by their ordered convolution.

The expansion lemma works for arbitrary local groups. For `Cycle.product`, assume that $X$ and the lower principal group `Q.glGroup.X` are second countable and that $\rho$ is admissible. Admissibility of $\rho$ is a separate hypothesis of the trace calculation. The principal data already supply admissibility for the principal representations. For `Cycle.trace` also assume that the upper principal group `L.glGroup.X` is second countable.

`Cycle.product` applies the binary twisted tensor trace formula `PairedExtension.twisted_tensor` and the two-factor case of `cyclicExternalTensorTrace`. Thus the twist on the exchanged copies evaluates the ordinary character at the convolution. Combining this with `ParabolicChart.InductionTraceStatement`, `Cycle.trace` gives

$$ d\,\widetilde\Theta_L(f) = (\Theta_\rho \otimes \widetilde\Theta_Q)(E.\mathrm{contract}) $$

for any expansion $E$ of $d$ times the normalized twisted constant term of $f$. The scalar is arbitrary so that the identity also applies to the sheet normalization of an ordered factor. This implication uses the induction trace statement and the model under the countability and admissibility hypotheses above. It makes no assertion that a particular principal pair has such a presentation or that contraction preserves matching.
