# Contraction from vanishing trace powers

Let $A$ be a finite-dimensional real associative algebra and write $T$ for
the trace of its left regular representation. The theorem
`isNilpotent_of_regularTrace_pow_eq_zero` proves that $T(x^m)=0$ for every
positive integer $m$ implies that $x$ is nilpotent.

The proof uses stabilization of the images of powers of multiplication by
$x$ on $\mathbb R[x]$. Write $x^n=x^n(xz)$ for some $z$ in this algebra.
Then $e=(xz)^{n+1}$ satisfies $x^ne=x^n$ and $e^2=e$. Since $e$ belongs
to $x\mathbb R[x]$, polynomial expansion gives $T(e)=0$. An idempotent
endomorphism has trace equal to the dimension of its image. Thus left
multiplication by $e$ vanishes, and evaluating it on $1$ gives $e=0$.

For a real reductive group with ambient algebra $A$,
`exists_adjoint_trace_lt_of_regularTrace_pow_eq_zero` gives a strictly
shorter adjoint translate of each nonzero Lie element $X$ satisfying these
trace identities. The function `adjointTraceEnergy` evaluates the positive
form `lieTraceForm` on two copies of $\mathrm{Ad}(g)X$. Its value at the
identity is the original squared length.
The argument derives the contraction from the derivative formula
`hasDerivAt_adjoint_exp_smul_apply` and the adjoint identities for left and
right multiplication in the involution trace form.

Indeed, at a minimum along the adjoint orbit, the derivative of squared
length in the direction $Z=[X^\dagger,X]$ must vanish. This derivative
is $2\langle[Z,X],X\rangle=-2\langle Z,Z\rangle$, so $X$ commutes with
$X^\dagger$. Then $X^\dagger X$ is nilpotent and has zero regular trace,
contradicting positivity of the squared length of $X$.
