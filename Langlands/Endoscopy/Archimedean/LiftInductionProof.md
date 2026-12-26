# Proof of induction from a normalizer lift

`liftInduction` proves `LiftInductionStatement`. The construction follows
Waldspurger, *La formule des traces locale tordue*, §§2.8–2.9, pp. 40–42,
for the point operator attached to a normalizer lift. It applies to the
induction used in Mœglin–Waldspurger, IV.1.2, p. 429.

## The second split exponent

Equality of the full Levi subgroups identifies the one-parameter
subgroups in their Lie algebras. By `mem_leviGroup_lieAlgebra` each
vector in the Levi Lie algebra for $P$ thus belongs to that for $Q$.
Every vector in the split part of $Q$ is self-adjoint and commutes with
this Lie algebra. The defining maximality of the split part of $P$ gives
the inclusion $\mathfrak a_Q\subseteq\mathfrak a_P$. Restriction of
$\nu$ gives the imaginary exponent $\eta$. The split exponentials agree
on this inclusion, so the required scalar action follows.

## Compatibility of normalized inducing actions

The automorphism $\theta$ preserves the Levi and takes $N_P$ onto $N_Q$.
Factorization into Levi and radical proves that it also carries the
inducing subgroups onto one another. The resulting topological group
isomorphism preserves the modular character. By
`modularCharacter_inducingSubgroup` this identifies the two values of
$\rho$ on corresponding split coordinates, using injectivity of the
real exponential.

`character_nilradical` uses contraction by powers of the regular split
element. Conjugates tend to the identity while the complex character is
constant on the sequence, so $\omega(n)=1$ on $N_P$. For $s=mn$ the
Levi projection of $\theta s$ is $\theta m$, and $\omega(s)=\omega(m)$.
Decomposing $m$ into its zero Levi and split parts and using the scalar
action rewrites the inducing action as
$$
r_P(s)=\exp(\rho_P(H_P(m)))\,\sigma(m).
$$
The corresponding formula for $Q$ and the lift relation on $m$ now
give $r_Q(\theta s)A=\omega(s)A r_P(s)$.

## Point operator and phase

Apply `inductionTransport` to these data. With a fixed unitary
intertwiner $J$ back to the original induction the composite $JU$ is a
twisted point operator. The lift fixes the inducing operator, hence all
the transport data by proof irrelevance. Uniqueness of the transport
therefore gives uniqueness of the point operator. For a phase $z$, use
$zA$ and $zU$, multiply each transported section by $z$, and retain the
same positive normalization. Complex linearity of $J$ gives $zJU$.
