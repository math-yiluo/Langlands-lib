# A sharp estimate from the imaginary dual

`Langlands.Endoscopy.Archimedean.PW.imaginaryAxisBound` proves
`ImaginaryAxisBoundStatement` in `PaleyWienerEstimate`. The argument uses
a single complex line and the right half-plane form of Phragmén–Lindelöf.

Fix $w$ in the complexified dual and put $a=\Re w$. Choose a complex
linear functional $L$ of norm at most one with $L(w)=\|w\|$, using
`exists_dual_vector''`, which also covers $w=0$. Along
$u(z)=w+(z-1)a$ the function
\[
 g(z)=(1+d+L(u(z)))^N \exp(-r\|a\|z) f(u(z))
\]
is entire. By `realPart_line`, $\Re u(z)=(\Re z)a$. In the closed right
half-plane the exponential factor therefore has modulus
$\exp(-r\|\Re u(z)\|)$. The triangle inequality and the bound on $L$
give $|1+d+L(v)|\le 1+d+\|v\|$. Consequently
$|g(z)|\le W_{r,d,N}(u(z))|f(u(z))|$ there.

`shift_size` bounds this expression by $(1+d)^N A$ using the individual
slice bound $A$, since $1+d+t\le (1+d)(1+t)$ for $t\ge 0$. On the
boundary $u(z)$ is imaginary, so $|g(z)|\le C$. In `halfPlane` the
individual bound implies both growth hypotheses of
`PhragmenLindelof.right_half_plane_of_bounded_on_real`, with exponential
coefficient zero. It follows that $|g(1)|\le C$. At $1$ the estimate using
$L$ is an equality, giving the claimed full bound.

This route differs from the source. Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1 (2016), IV.1.3, printed
pp. 429–432, compare the growth conditions (1)–(3) in the proof of the
lemma on p. 430. They use the Fourier representation (5)–(9), and their
estimate (4) on p. 431 bounds $N^{r+\epsilon}_N$ by the imaginary
seminorm of degree $4N+4D$, so it loses both radius and degree. The
statement proved here has the same radius, degree and constant on both
sides. The retained source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
