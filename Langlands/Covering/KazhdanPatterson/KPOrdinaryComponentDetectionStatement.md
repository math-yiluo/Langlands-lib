# Detecting finite characters in an ordinary summand

`KPOrdinaryComponentDetectionStatement` concerns an irreducible closed
subrepresentation $P$ of the canonical rank-two ordinary $L^2$ action.
Fix a set $A$ of subspaces containing $P$, a finite set $V$ of finite
places, continuous completion identifications with continuous inverses,
and local Haar measures. At every place of $V$ one can choose an irreducible
admissible representation occurring in $P$ through the indicated chart.
There is a tuple $f_0$ of local tests on which all their character
distributions $\Theta_v$ take value one.

Write $T$ for `kpAmbientTestProduct` and $d_P$ for `kpDiscreteTraceWeight`
relative to $A$. For every bounded $L$ commuting with the indicated local
actions and such that the discrete compressions of $T(f)L$ are trace class
for all $f$, the choices above satisfy

$$
d_P(T(f)L)=d_P(T(f_0)L)\prod_{v\in V}\Theta_v(f_v).
$$

Consequently, whenever the left side is nonzero, every factor
$\Theta_v(f_v)$ is nonzero. In particular the same choices work for any
family of such $L$. This is an internal consequence of finite-place
occurrence and `KPOrdinaryComponentWeightStatement`, isolating the local
nonvanishing needed when $f$ comes from orbital matching.
