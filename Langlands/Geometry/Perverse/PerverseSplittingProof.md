# A map from the sum of the perverse cohomology objects

`perverseSplitting` proves `PerverseSplittingStatement`. It uses
`middleAmplitude` to obtain a middle cut at zero whose t-structure is
bounded. The rest of the argument, `splitting_of_vanishing`, works for any
bounded t-structure $t$ on a triangulated category. There $H^i(K)$ means
$H^0(K[i])$, as in `MiddleAmplitudeProof`. For the middle t-structure
these are the objects of `perverseCohomology`, and the summands are the
objects `piece`.

First, one degree. Let $L=K[i]$ and $A=t^{\le 0}L$, so that
$H^0(L)=t^{\ge 0}A$. Apply $\operatorname{Hom}(H^0(L),-)$ to the
distinguished triangle

$$
t^{\le -1}A \longrightarrow A \longrightarrow t^{\ge 0}A
\longrightarrow (t^{\le -1}A)[1].
$$

The connecting morphism is zero by hypothesis. So by exactness the
identity of $H^0(L)$ lifts to a section $s$ of the projection
$\pi\colon A\to H^0(L)$, that is $\pi\circ s=1$. The projection $\pi$ induces an
isomorphism on $H^0$, hence so does its section $s$. The map $A\to L$ also
induces an isomorphism on $H^0$, and so does the composite
$H^0(L)\to A\to L$. Precompose it with the isomorphism
$H^i(K)[-i][i]\simeq H^i(K)$ and take the preimage under the shift by
$i$, which is fully faithful. This gives a map
$s_i\colon H^i(K)[-i]\to K$ inducing an isomorphism on $H^i$.

Next, the sum. Let $a,b$ be lower and upper bounds for $K$. Choose such
maps $s_j$ for $j\in[a,b]$ and let
$f\colon\bigoplus_{j\in[a,b]} H^j(K)[-j]\to K$ be the map with components
$s_j$. Fix a degree $i$. Each $H^j(K)$ lies in the heart, so its shift by
$-j$ is bounded above and below by $j$. The two vanishing criteria of
`MiddleAmplitudeProof` then give $H^i(H^j(K)[-j])=0$ for $j\neq i$. For an
additive functor $G$, applying $G$ to the identity of a finite biproduct
gives $\sum_j G(\iota_j)\circ G(\pi_j)=1$. With $G=H^i$, all terms except
$j=i$ vanish. If $i\in[a,b]$, then $H^i(\iota_i)$ is therefore an
isomorphism with inverse $H^i(\pi_i)$. As $f\circ\iota_i=s_i$ induces an
isomorphism on $H^i$, so does $f$. If $i\notin[a,b]$, every summand has
zero $H^i$, so the sum does too; this includes the case of an empty
interval. The bounds on $K$ and the same criteria give $H^i(K)=0$. Hence
$H^i(f)$ is a map between zero objects and so an isomorphism. By
`isIso_of_cohomology`, $f$ is an isomorphism, and its inverse is the
required isomorphism.
