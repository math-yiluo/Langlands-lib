# Projecting a triple to the required grades

This is a reduction of the graded triple problem to a nilpotence bound and
a linear equation in the ambient Lie algebra. It extends the coefficient
construction in `Langlands.Endoscopy.Weighted.GradeBracketAveraging` to
arbitrary degrees.

## Coefficients of the universal orbit

Let a diagonalizable group with character group \(\Lambda\) act by
automorphisms on an affine group scheme \(G\) over a commutative ring \(R\).
Write \(P_n z\) for `Diagonalizable.Averaging.part a n z`, the coefficient
of degree \(n\) in the orbit vector of \(z\) evaluated at the universal
point over \(R[\Lambda]\). For \(G\) locally of finite type,
`differential_part` shows that after scalar extension every point acts
on this coefficient by the character \(n\). Indeed, translation of the
universal point multiplies that coefficient by the value of the character.
This gives membership in the scheme-theoretic weight space (`part_mem`).
The orbit vector of an element of degree \(r\) is a single monomial, so
`part_self` gives \(P_r x=x\) for such an element.

The differential preserves brackets. Taking the coefficient of degree
\(r+n\) with the monomial for \(x\) in the second slot shifts extraction
in the first slot to degree \(n\). Coefficient extraction commutes with
bracketing against a constant vector. Thus `part_lie` and skew-symmetry
(`part_lie_left`) give
\[
 P_{r+n}[y,x]=[P_n y,x],\qquad P_{r+n}[x,y]=[x,P_n y].
\]
These arguments require no supply of roots of unity in the base ring.

## Applying the projection

For a \(\mu_m\)-action over a field \(k\), with \(m\ne0\) as a natural
number, take \(X\ne0\) of grade \(r\) and \(A=\operatorname{ad}X\).
`GradedNilpotent.gradedTriple_of_ad_sq_range` assumes \(A^n=0\),
\(n+1<\operatorname{char} k\) and \(A^2 z=X\) for some \(z\).
Take \(f=-2z\), \(h=[X,f]\), and \(H=P_0h\). Then \([h,X]=2X\).
Projecting this equation gives \([H,X]=2X\), and \(H=[X,P_{-r} f]\).
The bounded Euler element lemma of `Langlands.Algebra.BoundedNilpotentTriple`
now gives a triple \((H,X,Y)\). Projecting \(Y\) to grade \(-r\)
preserves \([X,Y]=H\) and \([H,Y]=-2Y\) by the bracket identities.
The result is a triple of grades \(0,r,-r\).
