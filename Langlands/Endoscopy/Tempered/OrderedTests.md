# Ordered endoscopic tests and the local simultaneous comparison

The identity-component convention and index factors come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §D.2, especially Remark D.2.2 on p. 182. `TablePlace.orderedTests` is a derived transport lemma for `Simultaneous.Transfer` at one place. It constructs two test maps from geometric coordinates, hypotheses on the allowed test spaces and an identification of the target distribution.

## Source

Write $H$ for the identity component in `TablePlace`, $c$ for its chosen involution, and $e$ for the chart from the source of the localized comparison to $H$. The reference space `smoothSpace` evaluates all Schwartz–Bruhat functions, with no outer restriction. Each list of orbits on it supplies integrability on this entire space. Thus `Orbits.form` is a sum of linear orbital integrals, with value `Orbits.raw` on the underlying function. If $c^{-1}$ preserves Haar measure and carries the weighted rational classes and centralizer measures to the same list up to `Orbits.Coordinates`, `raw_comp` and linearity give

$$
 A_\gamma\left(\tfrac12(f+f\circ c^{-1})\right)=A_\gamma(f).
$$

The localized source is assumed to realize all smooth tests in the chart fixed by its indicated outer automorphisms. Each such automorphism is required to send a point in the chart to itself or to its image by $c$. Since $c$ is involutive the displayed average is invariant. `realizeAverage` chooses a source test $\varphi(f)$ realizing its pullback by $e$.

## Target and matching

For the ordered full groups $L,R$ let $U=L^\circ\times R^\circ$ and let $\delta$ identify the localized target with $U$. The two connected tests $p_+,p_-$ are already extended by zero. Their tensor `productTest` vanishes off $U$. Restrict it to this closed subgroup and pull back by $\delta$ to obtain a smooth test $t$. The target is assumed to realize all smooth tests, so choose $\psi(p)$ realizing $t$. `pairExtension_restriction` recovers the original tensor by undoing the chart and extending by zero from the open subgroup.

On smooth tests the target distribution at its specified measure must agree with the tensor of the two `packetAtZero` distributions after `pairExtension`. `Distribution.tensor_apply_tensor` and expansion of each normalized finite sum then give

$$
 T(\psi(p))=S_+(p_+)S_-(p_-),
$$

where the two `connectedValue` factors have their own component indices and occurrence sets. No permutation or identification of the two factors is used.

Finally, assume that packet-table matching of the extension of $f$ by zero with $p$ implies equality of the reference sums $A_\gamma(f)$ and $B_\gamma((p_+\otimes p_-)|_U)$ for every regular index. The charts must carry the two localized lists to those reference lists by `Orbits.Coordinates` and transport the ambient measures. Applying `raw_comp` on both sides and the source averaging identity proves `T.Matches` for the chosen maps. The comparison does not construct transfer factors or prove reference matching or the spectral identification. The choices of realizations need not be linear.
