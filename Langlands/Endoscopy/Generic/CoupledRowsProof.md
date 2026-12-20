# Averaging a matched pair of Lie algebra tests

`Langlands.Endoscopy.Generic.coupledRows` proves `CoupledRowsStatement`.
It turns a comparison for the connected tests into `SplitGerms` for
`ClassicalPacket.averagedMatching`. The input comparison, the three lifts
and the two coupled row actions are hypotheses. The argument is the row
criterion for the averaging step described in `CoupledRows`.

## Transport of one equation

Write $A_i(f)$ and $B_i(g)$ for the two weighted sums in equation $i$ of
`LieMatches`. Fix one pair of lifts $E,E'$ and let $\tau_E f=f\circ E^{-1}$.
For a source term with representative $x$ and corresponding representative
$y$ in row $j$, the transport gives $E x=h^{-1}\cdot y$.
`OrbitTransport.measure` supplies a measure-preserving homeomorphism of
the two left quotients sending $[a]$ to $[h c(a)]$. Since $E$ is an
involution intertwining the group actions,
\[
 E^{-1}(a^{-1}\cdot x)=c(a)^{-1}\cdot(h^{-1}\cdot y)
                     =(h c(a))^{-1}\cdot y.
\]
Changing variables therefore identifies the corresponding integrals.
`RowTransport.value` reindexes the finite sum by the given bijection of
terms and uses the weight relation to obtain $A_i(\tau_E f)=z A_j(f)$.
The same calculation on the other side gives $B_i(\tau_{E'}g)=z B_j(g)$.

Let $P_E f=(f+\tau_E f)/2$. For a matching pair, `CoupledRows.average`
uses linearity and the common $j,z$ to deduce
\[
 A_i(P_E f)=\tfrac12(A_i(f)+z A_j(f))
           =\tfrac12(B_i(g)+z B_j(g))=B_i(P_{E'}g).
\]
This uses matching at $i$ and $j$ and allows $z=0$. A new pair of lifts
can use different choices of $j$ and $z$.

## Passing to group tests

For a scaled chart family $C_n$, `GermModel.Scaled.pullback_eq` identifies
$C_n(\tau_E f)$ with $C_n(f)\circ c^{-1}$ for all large $n$.
`GermModel.Scaled.average` also imposes `InChart` for $f$, $\tau_E f$ and
$P_E f$ at the same $n$. On the chart target, evaluate at the inverse
image and distribute the common dilation scalar over the mean. Off the
target, all three group tests vanish. Thus eventually
\[
 C_n(P_E f)=\operatorname{outerAverage}_c(C_n(f)).
\]
This argument works for arbitrary choices of scaled charts, even without
linearity of $C_n$.

## Two independent factor averages

After identifying the models with those of the given `GermComparison`,
its Lie relation is `LieMatches`. Apply the first coupled action and then
the second. The resulting matching pair is $P_E(P_E f)$ and
$P_{E_2}(P_{E_1}g)$. Apply the original transfer to that pair. For all
large $n$ its group matching holds together with the four chart identities
for the successive averages. The target averages occur in the order of
`productAverage`, first the positive factor and then the negative factor.
On the source, `twice_average` uses involutivity of `U.c` to reduce the
two group averages to one. This yields exactly `averagedMatching`.

The existence of a matching Lie test, Fourier compatibility and the
regular orbital identity in `Transfers` carry over unchanged. Finally,
`orbitSymmetry` applied to each lift and the corresponding invariant
regular orbital measures gives the source, positive and negative
symmetries required by `SplitGerms`.
