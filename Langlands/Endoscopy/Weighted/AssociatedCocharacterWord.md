# A cocharacter from two polynomial exponentials

The construction in `GradedNilpotent.AssociatedConstruction` uses the
antidiagonal and diagonal words from elementary $2$ by $2$ matrices. All
computations take place in the given group and its Lie algebra. The two
inputs for the conjugation calculation are additive curves with prescribed
adjoint exponentials and `RegularCurveAdRigidityStatement`.

## Conjugation by the antidiagonal word

Let $(D,X,Y)$ be an $\mathfrak{sl}_2$ triple over an algebraically closed
field $K$ of characteristic $p>3$. Suppose the curves $f,g$ in a connected
reductive group $H$ have adjoint actions given by the truncated exponentials
of $X,Y$ respectively. Write

$$
w(t)=f(t)g(-t^{-1})f(t),\qquad d(t)=w(t)w(1)^{-1}.
$$

`IsAdjointExponential.triple` computes the adjoint action of $f(a)$ on the
triple. It fixes $X$, sends $D$ to $D-2aX$ and sends $Y$ to $Y+aD-a^2X$.
The series stops at degree two since the third bracket vanishes. The same
calculation on $(-D,Y,X)$ applies to $g$. Substitution gives

$$
\operatorname{Ad}(w(t))X=-t^{-2}Y,\qquad
\operatorname{Ad}(w(t))Y=-t^2X.
$$

For the second equality one can apply the first at $-t$ and use
$w(-t)=w(t)^{-1}$. The lemma `exponential_intertwine` transports the
adjoint series term by term under an additive semilinear map intertwining
the bracket operators up to a scalar. In particular, if
$\operatorname{Ad}(h)X=cY$, conjugating $f(a)$ by $h$ gives the same
adjoint action as $g(ca)$. Both curves are polynomial and start at the
identity. Rigidity makes them equal. Thus `wordSwap_of_exponentials`
proves both conjugation formulas in `WordSwap`.

## Multiplicativity and regularity

Conjugation by $d(s)$ scales the two parameters by $s^2$ and $s^{-2}$.
It therefore sends $w(t)$ to $w(s^2t)$. The square $w(1)^2$ centralizes
all $w(t)$ and $d(t)$. Taking a square root of $t$ now shows that
$w(t)^2=w(1)^2$. Consequently $w(1)$ inverts $d(t)$ by conjugation, and

$$
d(s^2t)=d(s)d(t)d(s).
$$

The last formula gives $d(z^n)=d(z)^n$ by induction in steps of two.
When $K$ is algebraic over a finite field $k$, any two units lie in the
finite intermediate field they generate over $k$. Its unit group is
cyclic, so both are powers of a single unit. This proves multiplicativity
without presupposing that the values of $d$ commute.

`regular_diagonal` evaluates the polynomial representatives of the curves
on the universal Laurent unit and its negative reciprocal. It uses the
Laurent model of $\mathbb G_m$ to obtain a morphism with values $d(t)$.
`isMonHom_of_field_mul` checks the unit law at $1$ and the multiplication
law on rational points of $\mathbb G_m\times\mathbb G_m$. This product is
smooth, hence reduced, and the target is separated. Equality on rational
points over the algebraically closed field suffices. The resulting
`WordSwap.exists_cocharacter` supplies the cocharacter and all the
identities in `IsWeylWordCocharacter`.
