# Evaluating the selected families on connected tests

`Langlands.Endoscopy.Tempered.selectedTrace` proves
[`SelectedTraceStatement`](SelectedTraceStatement.md). Write $O$ for the selected
`operatorSum` and $S$ for the weighted character `CharacterFamily.weighted`.
Let $q$ be the source index and $q'=q_+q_-$ the product of the two target
indices. The proof evaluates the two local terms separately before it uses
matching.

## Operator trace

In `operator_value`, the inclusions and projections from `BlocksAt` resolve
the identity on the carrier of `localModel D k`. The first part of
`Model.hasFiniteTrace` supplies the finite-rank representative whose trace
is the matrix trace defining the operator term of `D.pair k`. This completes
an `OperatorModel`, so `tableTrace` identifies the term with the packet
operator evaluated on the zero extension of the averaged test.

The first conclusion of `tableOperatorDetection` removes the average using
ambient conjugation and preservation of the restricted Haar measure. It
also expands the trace using `BlockResolution`. Blocks tagged `none` give
zero. Each tag $d$ contributes the twisted distribution for the operator
$\operatorname{count}(d) T_d$. The common count is $n$, so
`twistedDistribution_smul` takes $n$ out of every term. Thus

$$
  (D_k)_{\mathrm{op}}(\varphi f)=q^{-1}n\,O(f).
$$

## Stable trace

In `stable_value`, `OccurrenceAction.trace_eq` expands the model in
`StableBlocks`. The diagonal maps before weighting are identities, so the
trace for occurrence $j$ is the character $\Theta_{t(j)}(h)$ of the
representation with tag $t(j)$. Write $c_j$ for its coefficient before
division by $q'$. The finite sum identity `group_sum` interchanges the sums
over tags and occurrences. For each $j$ only the tag $t(j)$ contributes.
Using `StableBlocks.grouped` gives

$$
  (D_k)_{\mathrm{stable}}(\psi h)
   =(q')^{-1}\sum_j c_j\Theta_{t(j)}(h)
   =(q')^{-1}\sum_a m w_a\Theta_a(h)
   =(q')^{-1}m\,S(h).
$$

This step only requires the indicated sum of coefficients for each tag.
Individual occurrences with that tag may have different coefficients.

## Matching and the scalar

`ECR.Kind.index` is two for `evenO` and one in every other case. Since
$n$ and $m$ are nonzero, both $A=q^{-1}n$ and $B=(q')^{-1}m$ are nonzero
in $\mathbb C$. For a matching pair $f,h$, apply the assumed comparison
at $\varphi f,\psi h$. The two evaluations give $B S(h)=e(A O(f))$,
which is `Proportional` for the scaled distributions. Multiplying by
$B^{-1}$ gives $S(h)=(B^{-1}eA)O(f)$ for the selected families. The
argument allows any comparison scalar $e$, including zero.
