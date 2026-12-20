# Pulling Lie coordinates back to a disc

Ngô's Lemma 3.5.3 in *Le lemme fondamental pour les algèbres de Lie*,
p. 44, compares integrality of Lie algebra elements under the adjoint
action. `Loop.LieChart` records how to read the points of a given space
with action as infinitesimal group elements. It uses the point and action
conditions of `Lie.RelativeVector` while keeping the space and action
fixed. The conditions require natural bijections on **all** scheme tests
and identify the action with conjugation by a constant lift to the split
first-order thickening.

For a base change \(b:T\to S\), `project` sends a group element on a
thickened test over \(T\) to the original group over \(S\). It uses the
base change adjunction and the identification of the two thickenings.
This map is injective and respects multiplication, changes of test,
group homomorphisms and constant lifts. On the identity kernel it agrees
with `Lie.relativeKernelBaseChangeEquiv`.

`LieChart.pullback` composes the adjunction on points of the given space
with the chart and the inverse kernel comparison. The proofs of naturality
and conjugation apply the injective projection, using the pullback action
on the given space. `restrict` takes a global kernel element to the
base-changed group on any test and is compatible with further restrictions.
