# The Euler polynomial and the Deligne plane

`MiddleEuler.poly` uses the geometric Weil–Deligne pair over the local field $K$.
Write $I$ for inertia and $\Phi$ for geometric Frobenius. For an L-parameter
$A$, the polynomial is the determinant of $1-X\Phi$ on $(\ker N)^I$. The two
identities below are linear algebra consequences of this definition, used in
the normalizer comparison in `MixedMiddleFactorsProof`.

## Detecting the Deligne action

The base Weil equivalence lets `completeReducibility` apply to the matrix
representation on the standalone Weil group times $\mathrm{SL}_2$. Equal
characters then give a change of basis by `equiv_of_character_eq`. This
conjugacy descends to the monodromy kernel and its inertia invariants. In
particular, if the trace is independent of the Deligne variable, the
representation is conjugate to the one obtained by setting that variable
equal to one. Its Deligne action is trivial, so its root derivative vanishes.

`scale` uses an injective linear map onto the monodromy kernel, intertwining
inertia and scaling Frobenius by $a$. Lifting its values into the coordinates
of `localWDPair` gives a bijection on the invariant spaces. Conjugacy and the
determinant formula replace the argument $z$ by $az$ in the Euler polynomial.

## The half-shift

Suppose $A$ has trivial Deligne action and the character of $B$ is the product
of the character of $A$ and the trace of the standard Deligne plane, with the
corresponding rank equality. By character comparison one can compute with
$A\otimes\mathbf C^2$. In `tensorSlices` coordinates its monodromy sends
$(x,y)$ to $(y,0)$. Thus $x\mapsto(x,0)$ supplies the injection in `scale`.
The norm diagonal acts on the first coordinate by the positive square root of
the geometric norm. This is one on inertia and $q^{-1/2}$ at $\Phi$, where
$q$ is the residue cardinality. Applying `scale` also to the identity on $A$
gives `shift`, namely $P_B(z)=P_A(q^{-1/2}z)$.

## Reversal

Assume further that a degree-preserving Weil automorphism $c$ satisfies
$\operatorname{tr} A(w,1)=\operatorname{tr} A(c(w)^{-1},1)$. Triviality of
the Deligne action identifies the range of the Weil action with the range of
the full action, giving semisimplicity on the Weil group. Character comparison
identifies the pullback by $c$ with the dual. Degree preservation leaves the
invariant space unchanged and gives the same action there, since
$w^{-1}c(w)$ belongs to inertia. Continuity supplies finite inertia image, so
`eulerPolynomial_invariants_dual_eval` computes the dual determinant on the
original invariant space with inverse Frobenius.

For $T$ the action of $\Phi$ on this space, both $T$ and $T^{-1}$ therefore
give $P_A$. For $z\ne0$ the factorization
$$1-zT=(-zT)(1-z^{-1}T^{-1})$$
gives `reciprocal`,
$$P_A(z)=\det(T)(-z)^d P_A(z^{-1}),$$
where $d$ is the dimension of the fixed space. The determinant is nonzero
because $T$ has an inverse. The argument includes $d=0$.
