# Inducing a unitary normalizer lift

`LiftInductionStatement` expresses the passage from the normalizer of a
Levi representation to the twisted point operator. It specializes the
construction in Waldspurger, *La formule des traces locale tordue*,
§2.8, pp. 40–41 and §2.9, p. 42, to the real normalized induction of the
Library. Mœglin–Waldspurger, IV.1.2, p. 429 uses this construction for
elliptic triples.

Let $p$ be a lift with point $\delta$, unitary representation $\sigma$
of a full Levi $M$, and unitary operator $A$. Let $P,Q$ have full Levi
$M$. The character $\omega$ is continuous and unitary, and
$\theta=\operatorname{Ad}_\delta$ is bicontinuous and takes the
nilradical subgroup of $P$ onto that of $Q$. The lift already gives
$\theta M=M$ and $\sigma(\theta m)A=\omega(m)A\sigma(m)$ on $M$.
Suppose that on the split component for $P$ the action is scalar with
imaginary exponent $\nu$.

`NormalizerLift.zeroLeviRep` is restriction to the zero Levi.
`inducedRep` is its normalized induction at the indicated split
exponent. The statement supplies a corresponding imaginary exponent
$\eta$ for $Q$ and proves existence of `Transport` data with inducing
operator $A$, hence a unique positively normalized unitary transport
$U$ between the two inductions. The compatibility on the full inducing
subgroups comes from the modular character formula for the normalizing
factor and the triviality of $\omega$ on the nilradical subgroup.

For any fixed ordinary unitary intertwiner $J$ back from the $Q$ model,
`IsInduced` specifies the point operator by $T(\delta)=JU$.
There is a unique twisted intertwiner satisfying this condition.
Multiplying the lift by a phase $z$ multiplies its point operator by $z$
with the same $J$. This statement neither constructs the normalized
ordinary intertwiner nor asserts independence of the choice of parabolic.
