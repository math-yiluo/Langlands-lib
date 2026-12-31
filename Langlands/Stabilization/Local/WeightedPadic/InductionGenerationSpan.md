# Irreducible generators of the twisted trace span

`Generation.irreducibleSpan` proves `Generation.IrreducibleSpan` from
`InductionGenerationInputs`. This is a consequence of admissible unitary
semisimplicity, Schur's lemma and the diagonal trace formula. The argument
adapts the decomposition in `BaseChange.TwistedCharacter.CharacterTwistDevissage`
to simultaneous twisting by a character and an automorphism, with a unitary
normalization of each nonzero diagonal term.

## Diagonal terms

Write $\pi$ for the underlying representation and $A$ for its twisting
operator. Van Dantzig's theorem supplies cofinal compact open subgroups.
The invariant positive form and admissibility give algebraic semisimplicity
by `admissibleUnitarySemisimplicity`. Finite length implies Noetherianity,
so `BaseChange.exists_irreducible_diagonal_resolution` supplies finitely many
irreducible subrepresentations $B_i$ with inclusions $j_i$ and equivariant
maps $q_i$ such that $\sum_i j_i q_i=1$. Admissibility descends along the
inclusions. By `BaseChange.twistedDistribution_eq_sum_diagonal`, the trace
is the sum of the traces on $B_i$ with operators $T_i=q_i A j_i$.

Let $\rho$ denote the action on one $B_i$ and $\theta$ the automorphism on
rational points. Equivariance of both maps gives
$$
\rho(\theta(g))T_i=\omega(g)T_i\rho(g).
$$
Thus $T_i$ intertwines $\omega\otimes\rho$ with $\rho\circ\theta$.
Both representations are irreducible, so $T_i$ is zero or bijective. The
zero case contributes zero by linearity in the operator.

## Unitary normalization

Restrict the given invariant positive form along $j_i$, obtaining $b$.
For bijective $T_i$, the form $d(v,w)=b(T_i v,T_i w)$ is positive definite.
The displayed covariance and $|\omega(g)|=1$ give invariance of $d$.
By `InvariantPositiveForm.exists_pos_rescale_eq` there is a real $a>0$ with
$d=a b$. Hence $a^{-1/2}T_i$ preserves $b$ and satisfies the same covariance.
Every irreducible subquotient of $B_i$ is a subquotient of $\pi$ by composing
the embedding with $j_i$. This gives the required temperedness, and
irreducibility gives finite length. The normalized operator therefore defines
a `TemperedOmega` on $B_i$. By `BaseChange.twistedDistribution_smul` its trace
is $a^{-1/2}$ times the original diagonal term. Multiplying back and summing
proves membership in the complex span.
