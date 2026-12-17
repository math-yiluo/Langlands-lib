# Contraction and constancy of the characteristic

`Langlands.Ngo.KostantDilation.characteristic_line` concerns a Lie vector
$x$ over an algebraically closed extension $K/k$ in the span of the
nonpositive principal grades. For the lowering vector $f$ it proves
$\chi(x+cf)=\chi(x)$ as $K$-points for all $c\in K$. This supplies a
line in one characteristic fibre for the specialization argument.

## Extending the inverse cocharacter action

Let $m$ be `positiveScale`. For a vector of degree $-n$ with $n\geq 0$,
`scale_grade` identifies the action of the positive cocharacter at
$a^{-1}$ with multiplication by $a^{mn}$. Thus its values at $a\ne0$
extend to a Lie vector over $K[X]$ by multiplying the base vector by
$X^{mn}$. The evaluation maps `evalLie` are semilinear for polynomial
evaluation. Induction over the supremum of grades and then over the
$K$-span gives a polynomial Lie vector $P$ for $x$. Its values at units
are the indicated translates of $x$.

## Comparing at zero

For an adjoint invariant $F$, naturality of `Lie.evaluation` identifies
specializations of $F(P)$ with the evaluations of $F$ on the specialized
Lie vectors. At every nonzero scalar these give $F(x)$. The polynomial
$X(F(P)-F(x))$ therefore vanishes everywhere on the infinite field $K$.
Polynomial extensionality and cancellation of $X$ give $F(P(0))=F(x)$.

The same construction for $x+cf$ uses $P+cX^m f$, since the lowering
vector has degree $-1$. Positivity of $m$ ensures that the two extensions
have the same value at zero. Thus all adjoint invariants agree at $x+cf$
and $x$. The algebra equivalence in `IsCharacteristicMap` realizes the
coordinate functions of the toral base by such invariants, giving the
claimed equality of morphisms.
