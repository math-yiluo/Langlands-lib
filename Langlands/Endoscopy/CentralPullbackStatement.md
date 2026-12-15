# Unitary action on the central quotient

`Langlands.Endoscopy.RationalPullback.Central.CentralPullbackStatement` joins
four propositions. This module states them without proofs. The pointwise
formula, its independence of the rational element and its covariance come
from C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.1, printed pp. 1203–1204
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The Hilbert space formulation and change of coordinates derive from that
formula using [the section and characters](CentralPullback.md).

## CoordinatesStatement

Fix `Datum Γ A` and a `Section A π` of $\pi:Y=\Gamma\backslash G\to Q$.
Every actual left invariant $\chi$-equivariant function $\phi$ satisfies

$$\bar\phi(y)=p_s(y)\bar\phi(s(\pi y)).$$

Every function $f:Q\to\mathbb C$ is the restriction of a unique such $\phi$.
Indeed the reconstruction on the right with $f$ in place of $\bar\phi\circ s$
uses a phase well defined because $\chi$ kills the stabilizer. For any
measurable structure and measure $\nu$ on $Q$, an invariant $\phi$ represents
a unique vector exactly when it transforms by $\chi$ and its restriction is
`MemLp` of exponent two, including a.e. strong measurability. Every vector
has an actual equivariant representative. Uniqueness here is of the vector
for fixed $\phi$. Different representatives can agree almost everywhere
in section coordinates.

## ActionStatement

Equip $Y$ with its Borel structure and $Q$ with a measurable structure and
measure $\nu$. Assume continuity of $\omega$, measurability of $\pi$, $s$
and the complex phase $p_s$, and `Invariant D S ν`. This last predicate
requires measure preservation of the induced right translations and inverse
twist, and measurability of the induced forward twist. There is no continuity
hypothesis on $\chi$ beyond the stated measurability of the composite phase.

The target gives families $R,T$ of unitary operators satisfying `Realizes`.
For every such pair, if $\phi$ represents $v$ then $R(x)v$ is represented by
$g\mapsto\phi(gx)$ and $T_d(a)v$ by

$$g\mapsto\omega(t)\phi(t),\qquad t=\theta^{-1}(d^{-1}ga).$$

The remaining assertions give $R(1)=1$, $R(xy)=R(x)R(y)$,
$R(z)=\chi(z)1$ for $z\in A$, and, for all $d,e\in\Gamma$ and $a,x,y\in G$,

$$T_d(a)=T_e(a),\qquad T_d(xa\theta(y))=\omega(y)R(x)T_d(a)R(y).$$

The formulas arise by applying the [pointwise laws](RationalPullbackProof.md)
to actual representatives. For unitarity, the base maps are invertible
because the right translations and the automorphism preserve the orbit
relation in both directions. Their measurable inverses permit inverse
pullback, and the multipliers are measurable of modulus one. Measure
preservation transports a.e. equalities separately for each parameter.
There is no assertion about joint continuity, discrete subspaces or traces.

## ChangeStatement

Keep $\pi$ and $\nu$ fixed. Under the same hypotheses, take any second
section with measurable representative and complex phase. The base maps
are intrinsic and `Invariant` holds for the second section. Set
$b(q)=p_s(s'(q))$. The new restriction equals $b$ times the old one
pointwise for equivariant functions, preserving `MemLp`. Write $F_a=\pi t_a$
for the base map of the twist. It is unchanged and the multipliers obey

$$m'_a(q)b(F_a(q))=b(q)m_a(q).$$

Indeed moving the initial representative by $z\in A$ contributes
$\omega(\theta^{-1}z)\chi(\theta^{-1}z)=\chi(z)$, and the final representative
changes by the phase at $F_a(q)$. The target gives a unitary $U$ acting by
multiplication by $b$, carrying the representation relation for $v$ to
that for $Uv$ in both directions. For any realizations in the two sections
it satisfies $UR(x)=R'(x)U$ and $UT_d(a)=T'_d(a)U$.

## TrivialStatement

For $A=\{1\}$ take $Q=Y$, $\pi=s=\mathrm{id}$ and $c=1$
(`identitySection`). Representation reduces to $\bar\phi=v$ a.e. Under
measure preservation of right translations and inverse twisting on $Y$,
any realization satisfies $R(x)=R_0(x)$ and, for $\omega=1$,
$T_d(a)=R_0(a)I_\theta$. For Borel $Y$ and continuous $\omega$ it satisfies

$$T_d(a)=R_0(a)I_\theta M_\omega.$$

These are `quotientRightRegular`, `twistOperator` and
`quotientCharacterMultiplier` of `Langlands.TraceFormula`, in the order of
[`L2ComparisonStatement`](RationalPullbackStatement.md). In particular,
$I_\theta R_0(y)=R_0(\theta(y))I_\theta$ has the direction used in
`IsotypicTrace.twistOperator_quotientL2RightTranslate`. In the Borel setting
the identity section and constant phase are measurable and the forward
homeomorphism is measurable, as required for existence in `ActionStatement`.
For an arbitrary measurable structure the unweighted comparison is conditional
on a realization and does not infer surjectivity from preservation by a
measurable bijection alone.
