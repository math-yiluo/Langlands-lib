# Positive involution on the adjoint Clifford algebra

`adjointCliffordDagger` proves `AdjointCliffordDaggerStatement`. The proof
uses the regular trace on the full Clifford algebra. It adapts the
orthogonal monomial basis and sign argument of `CliffordEvenCentralizer`
to an indefinite quadratic form and a dagger on the generators.

## Extending the involution

Let $J$ be a linear involution preserving a quadratic form $Q$ on a real
vector space $V$. Compose the Clifford algebra map induced by $J$ with
reversion. The resulting linear map $d$ reverses multiplication and sends
$\iota(x)$ to $\iota(Jx)$. Its square fixes scalars and generators, hence
is the identity by Clifford induction.

## Computing the trace pairing

Suppose $V$ has a finite ordered orthogonal basis $b_i$ satisfying
$Jb_i=r_i b_i$ and $r_i Q(b_i)>0$. For a subset $s$ let $E_s$ be the
ordered product of its Clifford generators. These elements form the basis
`cliffordOrthogonalBasis`. In $d(E_s)E_s$, the first generator and its
dagger meet in the middle and contribute the scalar $r_iQ(b_i)$. Induction
on the list gives a positive scalar multiple of the identity, whose
regular trace is positive because the identity has trace equal to the
number of basis elements.

For $s\ne t$, choose $i$ belonging to exactly one of the subsets. Reflection
in $b_i$ is defined since $Q(b_i)\ne0$. It changes the sign of $b_i$ and
fixes every other basis vector. The induced Clifford automorphism therefore
multiplies both $E_s$ and $d(E_s)$ by $(-1)^{[i\in s]}$, as seen by
induction on products and counting occurrences in the sorted list. Thus
it negates $d(E_s)E_t$. An algebra automorphism conjugates the associated
left multiplication operators, preserving regular trace. This forces the
off-diagonal trace to vanish. Expanding $x$ twice in the basis now gives
$$\operatorname{Tr}(L_{d(x)x})=\sum_s x_s^2\operatorname{Tr}(L_{d(E_s)E_s}).$$
When $x\ne0$, one coefficient is nonzero and the sum is positive.

## The Lie algebra

For the regular trace form $B(X,Y)=\operatorname{Tr}_A(L_{XY})$ take
$Q(X)=B(X,X)$ and $JX=X^\dagger$. Invariance of regular trace under the
ambient dagger gives $Q(JX)=Q(X)$. The compact and symmetric subspaces
are complementary and have eigenvalues $-1$ and $1$. Their cross terms
for the polar form vanish by $J$-invariance. Choose an orthogonal basis
for the restriction of the polar form to each subspace and combine them
by the direct sum equivalence. For $JX=rX$ with $X\ne0$ the required
inequality is $rQ(X)=B(JX,X)>0$, exactly the ambient positivity condition.
