# Weights of a compact matrix torus

This module develops the linear algebra needed to lift fixed points of an adjoint torus. It is an elementary matrix argument for use in the kernel calculation of Kottwitz and Shelstad, *Foundations of Twisted Endoscopy*, §2.1, p. 19, following (2.1.8). The matrix lemmas and their proofs are internal to this development.

Let $g$ be a complex matrix subspace closed under commutators and conjugate transpose, and let $t$ be a maximal commutative real subspace of its skew-Hermitian part `skew g`. For $H\in t$ write $A(H)=-iH$. A weight is a real linear form $\alpha$ on $t$ for which some nonzero $X\in g$ satisfies

$$[A(H),X]=\alpha(H)X\qquad(H\in t).$$

Zero is allowed as a weight. `HasWeight` denotes the equation alone, including the possibility that $X=0$.

## Joint eigenvectors

On each real matrix subspace the pairing $B(X,Y)=\operatorname{Re}\operatorname{tr}(X^*Y)$ is symmetric and positive definite. Cyclicity of trace gives $B([A,X],Y)=B(X,[A^*,Y])$. Thus the commutators with the Hermitian matrices $A(H)$ restrict to commuting symmetric endomorphisms of $g$ over the reals. The joint spectral theorem applies with the inner product built from $B$. On any nonzero joint eigenvector the eigenvalue function is linear, by cancellation of the vector in scalar multiples. In `commute_of_weights` we include each joint eigenspace in the kernel of a given commutator and take their supremum. This suffices to deduce commutation on all of $g$. For fixed $H$ the set of weight values at $H$ is finite since these are eigenvalues of one operator on the full matrix space.

## Simple weights and interpolation

Take $H_0\in t$ whose centralizer in `skew g` is contained in $t$. A weight vanishing there is zero. Indeed, if $X$ is a witness, $X^*$ has the opposite weight. Both $X-X^*$ and $i(X+X^*)$ are skew-Hermitian and commute with $H_0$, so both belong to $t$. It follows that $X$ commutes with $t$.

Call a weight positive if its value at $H_0$ is positive, and simple if positive and not a sum of two positive weights. `positive_induction` proves the corresponding induction principle by minimizing the positive value at $H_0$ among counterexamples. If $X,Y$ witness distinct simple weights $\alpha,\beta$, then $[X^*,Y]=0$. Otherwise the derivation identity makes $\beta-\alpha$ a weight. A nonzero value at $H_0$ decomposes one of the two simple weights, and a zero value forces equality.

Set $v_X=i[X,X^*]$. This belongs to $t$ by skew-Hermitian symmetry and the zero weight equation for $[X,X^*]$. The trace identity in `trace_direction` gives

$$ B(v_X,H)=B(X,X)\alpha(H). $$

For distinct simple weights the same trace identity applied with $H=v_X$ and eigenvector $Y$ gives

$$ B(v_X,v_Y)=B(Y,[[X,X^*],Y])=-B([X,Y],[X,Y])\le 0. $$

Here the derivation identity and $[X^*,Y]=0$ give the second equality using adjointness. Choose one witness per simple weight. The resulting $v_X$ are linearly independent by the positive definite pairing criterion `LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero`, with positive functional $B(-,H_0)$. The map $v\mapsto B(v,-)$ is injective, so the corresponding scaled functionals are independent too. Assign them the desired values scaled by $B(X,X)$, extend the functional on their span to the whole dual, and use finite dimensional reflexivity. Cancelling the positive scales yields `prescribe`, including the case of an empty family of simple weights.
