# Descent of the canonical weight on compact types

`BlockDescentStatement` gives a finite-dimensional step toward the descent
formula in Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, V.1.2, p. 471. It uses the regularized opposite-factor
quotient of Arthur, *Canonical normalization of weighted characters and a
transfer conjecture*, §2, and the descent conventions of `LeviWeights`.

## Induction in a common compact model

Write $a$ for the space of the smaller Levi and $b\subset a$ for the space
of the larger Levi. Let $x\in a^*$ be the real coordinate of an imaginary
parameter. The unitary chamber maps $N_S$ from the common compact type $H$
have analytic vector orbits and rank-one transitions. Assume that the coarse
maps $M_Q$ satisfy induction in stages. For each extension $Q\subset S$ of
chambers there is a fixed unitary $t$ between the target spaces with
$$ M_Q(\Lambda)=t\,N_S(x+\operatorname{extendParam}_{b,a}\Lambda). $$
Here $H$ is finite dimensional, and `extendParam` is dual to orthogonal
projection onto $b$.

For roots in the specified set $A$ with nonzero restriction to $a$, assume
opposite pairs $(r_\alpha,s_\alpha)$. `stageFactor` translates a factor by
$i x(\alpha_a)$ where $\alpha_a$ denotes `restrictedRoot`. `stageRoots`
retains just the roots nonzero on $b$, still indexed individually even
when restrictions coincide. The retained translated factors are opposite
pairs. At the coarse base zero the corrected block equals the fine corrected
block at base $x$ with extended displacement. This includes singular $x$.

## Descent at zero

The coarse chamber sum tends in norm through regular displacements to its
`continuedWeight` $W$. For any endomorphism $U$ of the compact type, set
$c_S(\lambda)=\operatorname{tr}(C_S(\lambda)U)$ with $C$ the fine
`canonicalBlock`. For a generic offset $\xi\in a\cap b^\perp$ the result is
$$
 \operatorname{tr}(W U)=\sum_L d(b,z,a,L)\,\operatorname{faceWeight}_{Q_L}(c).
$$
Here $z$ is the central space, $L$ ranges over `leviSpaces R a`, and
$d$ is `dDescent`, the measure factor for the two subspaces
$a\cap b^\perp$ and $a\cap L^\perp$ in $a\cap z^\perp$. The chamber
$Q_L$ is `descentSection` for $\xi$. The face weight uses the roots of
the corresponding Levi and the entries $c_{Q_L\cup S}$.

This statement concerns a single compact type. The realization of the stage
identity by group intertwiners, summation over types and identification of
face traces with traces on constant terms are separate issues.
