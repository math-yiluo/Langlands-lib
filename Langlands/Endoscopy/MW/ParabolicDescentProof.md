# Descent of a twisted parabolic point

`parabolicDescent` proves [the geometric criterion and the inner
specialization](ParabolicDescent.md) in Mœglin–Waldspurger I.3.1.

## Finding the rational origin

Suppose that $z$ is a geometric point of $\widetilde P$. In the rational
chart, the twisted condition says that $z$ conjugates $\theta(P)$ to $P$
over $\bar F$. The proof uses the [comparison of range conjugators with
base change](../../GroupScheme/RelativeLevi/ConjugatorBaseChange.md)
to express this as equality of subgroup functors.

Take a [minimal rational parabolic](../../GroupScheme/Rational/ParabolicContainsMinimalProof.md)
$Q$ in $P$. By [minimal parabolic conjugacy](../../GroupScheme/Rational/MinimalParabolicConjugacyProof.md),
there is $g\in G(F)$ conjugating $\theta(Q)$ to $Q$. Thus
$P'=\operatorname{Int}(g)\theta(P)$ also contains $Q$. Over $\bar F$,
$n=zg^{-1}$ sends $P'$ to $P$. Choose a Borel $B$ in $Q_{\bar F}$.
Then $P_{\bar F}$ contains both $B$ and $nBn^{-1}$.

The lemma `mem_of_two_borels` shows that $n\in P(\bar F)$.
Both Borels are Borels of the smooth connected group $P_{\bar F}$.
By [Borel conjugacy](../../GroupScheme/Absolute/BorelConjugacyProof.md)
there is $q\in P(\bar F)$ such that $qn$ normalizes $B$.
The [normalizer of a Borel](../../GroupScheme/Absolute/BorelNormalizerProof.md)
is the Borel itself, so $qn$ and hence $n$ lie in $P(\bar F)$.
Consequently $P_{\bar F}=P'_{\bar F}$. Equality of these represented
subgroups [descends](../../GroupScheme/SubgroupFunctor/FpqcDescent.md)
to $F$. Now $g$ is a rational point of $\widetilde P$, and the
[rational chart construction](ParabolicProof.md) supplies the origin for
the pair. Conversely any origin gives a geometric parabolic point by
extension of scalars.

## The inner case

Choose $z$ over $\bar F$ inducing the identity. It is a geometric point
of every parabolic normalizer, so the first part applies. For a point $p$
of $\widetilde M$ compare its action with that of $z$ after pullback to
any common test. Their ratio $pz^{-1}$ normalizes the pair and therefore
belongs to $M$ by `joint_iff`. It implements the action of $p$ there.

Conversely, if that action is implemented by an element of $M$ after
extension to $\bar F$, it preserves both subgroups after that extension.
With a rational origin fixed, membership in $\widetilde M$ is membership
of the corresponding translate in the represented image of $M$. This
descends along the faithfully flat quasi-compact projection to the original
test. The resulting action criterion depends only on the image of $M$,
so the choice of parabolic disappears.
