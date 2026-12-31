# Uniform realization by induction on the inducing dimension

`TraceImage.Realizes M` asks that for every input level $H$ there be an
output level $U$ working for every complex linear form $a$ on distributions
which is `Good` and vanishes on `blind M H`. A single $U$-biinvariant test
$f$ for that form must satisfy $x(f)=a(x)$ on all of `tempered M`. Both
vanishing and agreement can be checked on the respective trace generators
by linearity.

`TraceImage.of_descent` proves `UniformTraceImageStatement` conditional on
all six propositions in `TraceImageDescent`. The argument below is an
internal deduction from those hypotheses, using the distribution filtration
and the elliptic interpolation of `TraceImageInterpolation`. In particular
the existence of graded lifts, restriction properties and uniform compression
remain hypotheses.

## Subtracting a test

Write $E_f(x)=x(f)$. A compact open biinvariance level for $f$ exists by
`commonCompactOpenBiInvariance`. At that level $E_f$ vanishes on traces
without fixed vectors by the Hecke corner vanishing theorem. Thus
$a-E_f$ vanishes on the blind span for the intersection of this level and
$H$. For each compatible inducing family, `twistedInduction` gives compact
polynomiality. On the compact support of $f$, `PolynomialIntegration.polynomial`
expresses the integrated operator as a finite sum with phase coefficients.
Taking the finite rank trace gives a member of `phaseSpan`. Consequently
subtracting $E_f$ preserves `Good`.

## Tempered twists and lifting from a smaller group

`traceAt_mem_tempered` puts every imaginary twist of an irreducible
`TemperedOmega` datum in the tempered span. The height character is
unitary, has open kernel and is invariant under the twisting automorphism
by `twistedHeight_auto`. The same twisting operator still intertwines, and
the invariant positive form twists with the representation. Irreducibility
implies finite length here. To check temperedness, twist each subquotient
diagram by the inverse character, apply the original temperedness condition,
and use `unitaryTwistModCenter` to transfer the conclusion back. The origin
phase is one, so the resulting trace is precisely `traceAt`.

Suppose $a$ vanishes on `below M n`, and $I$ is a compatible induction map
from $N$ of dimension $n$ strictly below the dimension of $M$. By
`InductionRestrictionStatement`, $a\circ I$ is good and vanishes on a
suitable blind span. The induction hypothesis on $N$ produces $g$ with
$E_g=a\circ I$ on the tempered span. We also need $g$ to annihilate
`proper N`. The proof of `pull_lift` takes $g=0$ if $a=0$. Otherwise choose
$w$ with $a(w)\ne0$ and set

$$b=E_g-a\circ I,\qquad J(y)=I(y)+b(y)w.$$

By the twist result, $b$ vanishes on every generator tested in `IsInduction`.
Hence $J$ also satisfies `IsInduction`. The restriction hypothesis applies
to **both** maps. For $y$ in `proper N`, both images belong to `below M n`,
so $0=a(J(y))-a(I(y))=b(y)a(w)$. This gives $y(g)=0$ without requiring
membership of $y$ in the tempered span.

## Successive corrections and the uniform level

Start with the zero test at layer zero. Given a match on `below M n`, apply
the preceding lifting argument to the residual and the finitely many charts
from `GradedJacquetStatement`. For $x$ in `below M (n+1)` the graded
hypothesis writes $x$ modulo the previous layer as $\sum_i I_i(y_i)$ with
$y_i$ tempered. It also gives $x(L_i g_i)=y_i(g_i)$ for the tests just
constructed. The residual vanishes on the previous layer, so adding
$\sum_i L_i g_i$ gives agreement on the next layer. At the ambient Lie
dimension this gives a test $f$ matching on `proper M`.

For the original $H$, `CornerStatement` supplies $K,U$ before $a$ is
chosen. The residual $a-E_f$ kills `proper M`, so `interpolate` applies
with `IdentityInductionStatement`, `CuspidalSeparationStatement` and
`EllipticFinitenessStatement`. Its test $g$ makes $g+f$ represent $a$ on
`visible M K`. Compression gives a $U$-biinvariant test whose value at each
tempered trace equals the evaluation of $g+f$ at a visible distribution
differing from that trace by an element of `blind M H`. Since $a$ kills
this difference, the compressed test has the required values. Strong
induction on Lie dimension proves `Realizes` for every admissible source
in characteristic zero. Restriction to the generators gives the stated
uniform trace image conclusion.
