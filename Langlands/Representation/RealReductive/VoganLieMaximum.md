# Maximizing directions for shifted highest weights

For a symmetric weight basis extending a split Cartan weight basis from
$Q$ to $L$ along $j$, `directions` consists of the Cartan elements $X$
with $jX$ in the derived algebra of $L$ and with all the weights of $L$
real at $X$. This is a real vector subspace. Write $A$ for the sum of
the positive parts of the weights of $Q$ and $P$ for the corresponding
sum on the complementary family.

Assume the Weyl group of $Q$ preserves both weight families with
multiplicity and transports evaluation on this space of directions
(`OrbitSymmetry`). For a strictly dominant form $f$ relative to a real
regular $Y$, `chamber_of_maximum` puts any direction attaining the
upper bound $\operatorname{Re} f-P/2\le D(A+P)$ in the closed chamber
of $Y$. Indeed a reflection preserves both gauges. If a root positive
at $Y$ were strictly negative at the direction of equality, reflection
would strictly increase the evaluation by the coroot sign. The opposite
roots then give the other chamber inequalities.

`exists_bounded_of_symmetry` assumes further that a permutation negates
the complementary weights and $A+P$ is positive off zero. The algebras
are finite dimensional, $j$ is injective and $L$ has central radical.
Take a representation of $L$ on a nonzero complex inner product space,
locally finite on $Q$ with a unitary form there whose conjugation
preserves the Cartan and negates $Y$. Suppose the center of the
enveloping algebra acts by a character with a Harish-Chandra parameter
imaginary on the derived algebra in the sense of `ImaginaryOnDerived`.
Then some highest weight $\mu$ for $Q$ satisfies
$\operatorname{Re}(\mu+\rho_Y)(X)\le P(X)/2$ for all these directions.

This follows from `OrbitSymmetry.exists_bounded` on all shifted highest
weights. Local finiteness supplies one highest vector. By
`IsHighest.shift_dominant` and the chamber argument, a positive normalized
maximum gives a direction in the required chamber and violates the bound.
The descent `shifted_subset` thus applies there, yielding another shifted
highest weight up to the Weyl group.
