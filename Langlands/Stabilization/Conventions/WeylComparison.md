# The generalized discriminant in a rational chart

Arthur, *A stable trace formula I*, §1, printed p. 15
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
uses the coefficient of least degree with nonzero value in
\[
  \det((1+t)I-\operatorname{Ad}(x))=\sum_k D_k(x)t^k .
\]
This gives a field element, even at singular points. In particular the
degree selected is allowed to vary. In a chart with twist $\theta$,
`chartDiscriminant` applies this prescription to
$T_x=d(\operatorname{Int}(x)\circ\theta)$ by taking the trailing
coefficient of the characteristic polynomial of $T_x-I$.
`WeylComparisonStatement` identifies this construction for the identity
twist at **every** rational point with
`Langlands.Stabilization.Geometric.weylDiscriminant`.

Mœglin–Waldspurger, vol. I, I.1.3, printed p. 5 and I.2.4, printed
pp. 34–35 (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
use the absolute discriminant
\[
  D^{\tilde G}(\gamma)
    =\left|\det(1-\operatorname{ad}_{\gamma_{\rm ss}}
                \mid\mathfrak g/\mathfrak g_{\gamma_{\rm ss}})\right|_F
\]
and multiply the orbital integral by its nonnegative square root.
Here the fixed tangent space is $\ker(I-T_s)$ for the chart point $s$
of the semisimple part. The endomorphism on the quotient is induced by
$I-T_s$. This determinant before absolute value is both
`Endoscopy.SimultaneousTransfer.movingDet` on the differential and
`Endoscopy.Weighted.twistedDiscriminant` on the induced Lie equivalence.

The statement works over characteristic zero for a connected reductive
group. For the twisted comparison a positive power of the twist must be
inner over the algebraic closure. Semisimplicity of $s$ means preservation
of a geometric Borel pair by its twisted adjoint action. For such $s$
the two determinants are nonzero and equal to `chartDiscriminant` at $s$.
The same coefficient at $x$ equals this determinant whenever $T_x$
commutes with $T_s$ and $T_x-T_s$ is nilpotent. These are the linear
hypotheses used to pass to the semisimple part. They also apply at $x=s$.
The statement does not construct a Jordan decomposition.

Over a nonarchimedean local field the statement also identifies the
complex scalar obtained by applying the residue-normalized absolute
value and then the nonnegative real square root, with both
`sqrtDiscriminant` and the cast of `twistedDiscriminantFactor`.
The separate transfer scalar $d(\theta^*)^{1/2}$ of I.2.4, p. 35,
does not enter this orbital normalization.
