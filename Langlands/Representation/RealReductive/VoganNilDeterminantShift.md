# Removing the nilradical determinant from a Levi character

This is an internal calculation for the homology approach to the summand
comparison of Vogan, *Representations of Real Reductive Lie Groups* (1981),
Theorem 6.6.15, printed pp. 420–421.

Let $d$ be the trace of the Levi action on the full nilradical of a theta-stable
parabolic $Q$. The trace of a commutator vanishes, so $X\mapsto X+d(X)1$
defines an endomorphism of the Levi enveloping algebra. It preserves the
center by `scalarShift_mem_center`. For a Levi infinitesimal character $\psi$,
`Q.inputCharacter ψ` is the composite of $\psi$ with this endomorphism on the
center. `standardInput_character` shows that this is the character on the Levi
restriction of the inflated and determinant-twisted input when the original
module has character $\psi$.

For a parabolic pair module $T$, `Q.untwistedLevi T` restricts to the Levi
and twists by the determinant of the dual nilradical. The compact action gains
the scalar determinant at the inverse element, and the Lie action loses
$d(X)$ times the identity. In both directions the formula for the enveloping
action follows by checking the generators. If a vector in $T$ is a joint
eigenvector of the Levi center with character `Q.inputCharacter ψ`, apply that
eigenvector equation to the shift by $-d$ of each central element. The two
shifts cancel, giving the character $\psi$ on the same vector for the
untwisted action. No nilradical triviality is needed for this assertion.
