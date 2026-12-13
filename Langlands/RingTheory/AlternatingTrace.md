# Endomorphisms acting in the slots of an alternating map

Given a $K$-multilinear alternating map $L$ on finitely many copies of $V$
and an endomorphism $f$ of $V$, `alternatingVariation L f` applies $f$ in
each slot separately and sums the resulting values. This is the part of
first degree in a formal parameter $t$ in the substitution $1+tf$.

The sum is alternating. When two input vectors agree, terms that leave
both unchanged vanish, and the two terms changing one of these inputs
cancel by transposition. If there are at least as many slots as basis
elements of $V$, `alternatingVariation_eq` shows that the sum equals the
trace of $f$ times $L$. By multilinearity and alternation, it suffices to
test this equality on injective tuples of basis vectors. Any such tuple
uses each basis vector exactly once. Expanding each changed vector in the
basis leaves only the diagonal coefficient, because all other terms have
a repeated argument.

For $m$-by-$m$ matrices, `sum_update_mul_eq_trace` applies this computation
to left multiplication by $y$ with at least $m^2$ slots. Its trace on the
matrix-unit basis is $m\operatorname{tr}(y)$, since each diagonal entry
of $y$ occurs once for each column. This calculation gives a way to insert
matrix traces into alternating noncommutative products.
