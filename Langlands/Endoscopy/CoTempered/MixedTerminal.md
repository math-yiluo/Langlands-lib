# Terminal comparisons in a mixed GL sequence

The passage to the dual sequence in AGIKMS, Proposition 4.5.2 (printed pp. 94–95), uses the alternating Aubert action on the two irreducible ends of a single extension. This module explains how two comparisons made separately on the terminal quotients of their cut complexes can be used on that extension. The result assumes a quasicuspidal induction supporting the middle term and the scalar endomorphism property on its terminal quotient.

For `X` irreducible and supported by a block shape `B`, let $m_B$ be the natural number `B.length - 1`. The terminal quotient is irreducible by `irreducible_last`. The projection onto it is surjective, so the space in degree $m_B$ is nonzero. Any other support `C` forces all spaces above $m_C$ to vanish. Thus $m_B\le m_C$, and interchange gives `degree_eq`. In a sequence, the inclusion and projection exhibit both ends as subquotients of the middle term. Transitivity of smooth subquotients therefore gives `Sequence.supported` with the same inducing data for both ends.

`TerminalComparison` specifies a supporting shape and an intertwiner from the terminal quotient to a representation $\pi$ with a prescribed operator $A$. For the composite $f$ with the projection and the cut action $T_m$ in that degree, some $v$ must satisfy

$$ f(v)\ne 0, \qquad f(T_m v)=(-1)^m\beta A(f(v)). $$

This makes the intertwiner nonzero. For irreducible input and target, `resolves_comp` gives a resolution with terminal map $f$. The degree equality allows `TerminalComparison.resolve` to use any other support witness for the same input.

`Sequence.signedOfComparisons` assumes irreducible inputs and targets at the two ends, the pinned twist and the two equivariances of the target operators. It applies this argument to both ends with the support of the middle term. `Sequence.middle` resolves the middle terminal quotient in that common degree. The targets are admissible by finite length. Applying `Sequence.signedOfDetects` with the same GL Haar measure on both ends gives a nonsplit extension with that middle quotient and a signed twisted operator restricting to $rS$ and inducing $\beta A$. The scalars $r$ and $\beta$ come from the two comparisons. No formula relating them is assumed here.
