# Proof of the projected source trace calculation

`projectedSource` proves `ProjectedSourceStatement`, the source trace calculation of AGIKMS, Remark D.2.2, on averaged tests $f^+=(f+f\circ c^{-1})/2$.

## Transport of a selected block

`pull_average` shows that pullback by $c^{-1}$ fixes the averaged test `outerAverage c s`; it uses that $c$ is an involution, so that $c^{-1}\circ c^{-1}$ is the identity.

`orbit_trace` compares the twisted trace of each paired operator $(R_i,B_i)$ of a selection with that of its tag $d$. If the selection gives an equivalence $R_i\simeq Y_d$ carrying $B_i$ to $T_d$, then `BaseChange.twistedDistribution_eq_of_equivalent` transports the operator and the representation together. If it gives an equivalence $R_i\simeq Y_d\circ c$, then `BaseChange.twistedDistributionEquiv` also transports the group variable along $c$. Measure preservation of $c$ removes the change of Haar measure and `pull_average` removes the change of test. Either way the twisted trace of $B_i$ on $f^+$ equals that of $T_d$.

`group_orbits` sums these identities with the prescribed multiplicities $m_i$. It writes the common count $n$ as the sum of the $m_i$ over one fibre of the tag map and exchanges the two finite sums. Thus `orbit_trace` shows that the operator sum with the multiplicities $m_i$ placed on the paired operators equals $n$ times `operatorSum` of the selected family $(Y_d,T_d)$ on $f^+$.

## The two parabolic geometries

The ambient index $q$ (`sourceIndex`) is nonzero, by a case check of `ECR.Kind.index` on each kind, and $n\neq0$ by hypothesis, so the multiplier $q^{-1}n$ (`scale`) is nonzero.

* For `Detection`, `tableOperatorDetection`, applied to the averaged test, writes the packet-table operator on the zero extension as $q^{-1}$ times the operator sum with the block counts `S.count` on the paired operators. By `orbit_trace` with $m=$ `S.count` this is $q^{-1}n$ times the selected sum.
* For `TwoCoset`, `twoCosetDetection` gives the operator sum over the connected pieces of the residual occurrences on the averaged test. Here the selection uses the constant count $q$, and `constant_count` pulls this constant out of the operator sum, so `orbit_trace` gives $q$ times the pieces' sum equal to $n$ times the selected sum. Dividing by $q$ gives the formula.

Each branch also gives `LocalDetection` directly from its local data.

## Simultaneous places

Given `SourceAt` at a simultaneous place, `transportedAction` turns the realization on the induced occurrences into the block identities `BlocksAt` for the localized model. These blocks, the integrated action of the localized model and `Simultaneous.Model.hasFiniteTrace` form the operator model required by `tableTrace`. Its source identity equates the local operator on the image of $f$ with the packet-table value on the zero extension of $f^+$, which the previous section computed.
