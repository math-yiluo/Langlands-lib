# Transport of pointed monodromy in a common frame

`Langlands.Ngo.Nonstandard.pairedPointedMonodromy` proves
[`PairedPointedMonodromyStatement`](PairedWeylTwist.md). It applies the
compatibility of Weyl actions in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§1.12.4–6, pp. 24–25, to the semidirect product description in
§1.3.6, pp. 11–12 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The assertion transports a given homomorphism satisfying the two
[pointed monodromy equations](../PointedMonodromy.md) over any field
extension $\Omega/F$.

## Translation by a constant label

For a frame $s$ on any test $T$ write $w_s$ for the section in the Weyl
chart with constant label $w$. The lemma `pairedWeylAction_point` proves
$$
 g(w_s\cdot x)=e(w)_s\cdot g(x).
$$
Indeed, take the split algebra comparisons $t,c$ and the formula for $g$ in
charts from [`IsPairedTwistIso`](ToralDescent.md). The hypothesis
`IntertwinesWeyl` evaluated at $w$ gives the square on rational characters
for $w$ and $e(w)$, with pullback from $B$ to $A$. Since the second lattice
index is a unit, [`toralEquivariance`](ToralEquivarianceProof.md) gives the
commuting square for the split Cartan map $\tau$ induced by $t$.

Write $x$ in the Cartan chart using surjectivity. The two
[`action_chart`](../ToralTwistWeyl.md) identities and the chart formula for
$g$ express both sides in the target chart. Their split arguments agree by
applying the pullback functor along $S\to\operatorname{Spec} R$ to the
square $\tau\circ w=e(w)\circ\tau$ and precomposing with the split point.

## The two equations

For $\sigma\in\operatorname{Aut}_F(\Omega)$ put
$\pi(\sigma)=(w,d)$. By hypothesis $E(\pi(\sigma))=(e(w),d)$, so the
frame equation $\sigma s=s d$ holds unchanged. The action of $\sigma$ on
points is precomposition by `geometricGalois`. Associativity of composition,
the lift equation for $x$ and the constant-label identity give
$$
 \sigma(g(x))=g(\sigma x)=g((w^{-1})_s\cdot x)
   =e(w^{-1})_s\cdot g(x)=(e(w)^{-1})_s\cdot g(x).
$$
The inverse comes from the left Weyl action in the definition of pointed
monodromy. This argument needs neither regularity of $x$ nor an isomorphism
between the twisted Weyl group schemes.
