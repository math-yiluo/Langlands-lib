# Lifting conjugators to the fixed group

The theorem `signedOrbitSection` proves `SignedOrbitSectionStatement`.

Write $S$ for the signed adjoint on $M_{n+1}(E)$ and $\theta$ for the
signed twist `glTwist`. By `signedTrace`, $S$ is a unital, involutive
anti-automorphism with $S(g)=\theta(g)^{-1}$ for invertible $g$. It is
continuous because $M_{n+1}(E)$ is finite-dimensional over $F$. By
`signedShift`, the opposite unit shift $i(z)$ satisfies $i(z)^k=0$ exactly
when $k\ge n+1$, so $i(z)$ is nilpotent with $i(z)^n\neq0$.

Apply `isometrySection` to $S$, form matrix $1$ and $X=i(z)$. The
hypotheses hold: $S(i(z))+i(z)=0$ by skewness of $i$, and the matrix size
$n+1$ is at most $n+2$. This gives invertible matrices $b(Y)$ tending to
$1$ as $Y$ tends to $i(z)$. For $Y$ near $i(z)$ with $Y^{n+1}=0$ and
$S(Y)+Y=0$ they satisfy $S(b(Y))\,b(Y)=1$ and $Y\,b(Y)=b(Y)\,i(z)$.

The auxiliary lemma `liftAtOne` lifts $v\mapsto b(i(v))$ through the
topological embedding $\iota$. It takes a preimage under $\iota$ when there
is one and the identity otherwise. Both values have image near the identity
as $v$ approaches $z$, so the embedding gives convergence of the lift to
$1$ in $H$. Uniqueness of limits in the Hausdorff group $H$ then forces the
value at $z$ to be $1$.

Let $v$ be near $z$ with $i(v)$ nilpotent. The private lemma
`nilpotent_pow_card` (Cayley–Hamilton) gives $i(v)^{n+1}=0$, and
$S(i(v))=-i(v)$ by hypothesis. Then $S(b)\,b=1$ with $S(b)=\theta(b)^{-1}$
says $\theta(b)=b$, so $b=b(i(v))$ lies in the image of $\iota$ and equals
$\iota$ of the lift $a(v)$. Equivariance of $i$ and the intertwining
equation give $i(a(v)\cdot z)=b\,i(z)\,b^{-1}=i(v)$, and injectivity of
$i$ gives $a(v)\cdot z=v$.

Conjugation preserves nilpotence by the formula for powers of a conjugate,
so points of the orbit of $z$ satisfy the section identity near $z$. If
$i(v)$ is nilpotent and $z$ lies in the closure of the orbit of $v$, that
orbit meets the neighbourhood where the section identity holds. A point
$w$ of it then lies in the orbit of $z$, hence so does $v$; this proves
the closure exclusion.
