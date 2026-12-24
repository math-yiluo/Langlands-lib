# Descent to the quotient group

The diagram following (3.18) of T. Kaletha, *Global rigid inner forms*
(2018), §3.6, maps global rigid classes to $H^1(\Gamma,G/Z)$. Here
`toQuotientH1` works for any Galois-equivariant homomorphism
$q:G\to Q$ killing $Z$, in particular a quotient map on geometric
points. The target consists of ordinary classes with a locally constant
representative. No commutativity of $G$ is required.

Let $p:E\to\Gamma$ be the extension projection. For a rigid cocycle
$z$ and any normalized continuous section $s$, the section decomposition
and the condition on $q$ give $q(z(s(p(x))))=q(z(x))$. Thus the
function $\bar z(\sigma)=q(z(s(\sigma)))$ is independent of the lift
of $\sigma$ and is locally constant. Applying the equality at
$s(\sigma)s(\tau)$ gives the left cocycle law. A cohomology comparison
by $g$ maps to a comparison by $q(g)$.

`toQuotientH1_inflation` identifies descent of an inflated class with
ordinary change of coefficients by $q$. `toQuotientH1_map` proves
naturality in a commuting square of coefficient homomorphisms. Both
follow by evaluation at lifts. For `toQuotientH1_localization`, the
horizontal maps are localization of rigid classes and ordinary
Galois localization with compatible changes of coefficients. The
right vertical map is the local `Rigid.toQuotientH1`. Its choice of a
lift at each local Galois element maps under the localizing map to a
lift of the corresponding global Galois element. Evaluation there
proves the square commutes in ordinary local cohomology.
