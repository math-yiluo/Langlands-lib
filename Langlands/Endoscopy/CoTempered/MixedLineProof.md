# Restriction through moving root hyperplanes

`Langlands.Endoscopy.CoTempered.MainDiagram.mixedLine` proves
[`MixedLineStatement`](MixedLine.md). The main issue is that a denominator
in several variables could vanish along an entire line. Here the allowed
root coordinates rule this out for the dotted arrow, even when its
denominator vanishes at the marked point.

## The mixed line

Write $p(s)=(\lambda(s),e)$, where $\lambda_i(s)=s+(b-1)/2-i$ for
$0\leq i<b$. For each permitted root $a$ we have

\[
 a(p(s))=a(p(0))+m_as,\qquad
 m_a=\begin{cases}
 2 & a=\lambda_i+\lambda_j,\\
 1 & a=\lambda_i\text{ or }\lambda_i\pm\mu_j.
 \end{cases}
\]

`Mixed.Root.surjective_exponents` takes $s=(w-a(p(0)))/m_a$ to reach
any $w\in\mathbb C$. The first case includes $i=j$. For each factor
$\varphi_a$, choose $w$ with $\varphi_a(w)\ne 0$. The entire function
$s\mapsto\varphi_a(a(p(s)))$ is therefore nonzero somewhere.

By isolated zeros, an entire function is either zero near a given point
or nonzero throughout some punctured neighbourhood of that point. In
`punctured_ne` the identity theorem excludes the first case whenever the
function has a nonzero value anywhere on $\mathbb C$. Applying this to
each factor and inducting on the list gives `Mixed.poles_eventually_ne`.
The common denominator $d$ of the five other arrows satisfies $d(p(0))\ne 0$.
Consequently the dotted denominator

\[
 D(p)=d(p)\prod_a \varphi_a(a(p))
\]

is nonzero at $p(s)$ for all sufficiently small nonzero $s$. It is entire
on the full parameter space by linearity of the root coordinates and the
finite product rule (`Mixed.poles_entire`).

## Restricting a coefficient

`Mixed.Cleared.restrict` applies to any entire curve $L$ on which the
entire denominator $q$ has a nonzero value at some $L(t)$. For a fixed
input and algebraic output functional in the charts at the origin, let
$h$ be the entire numerator supplied by `Cleared`. The coefficient on the
curve equals $(h\circ L)/(q\circ L)$ wherever $q\circ L$ is nonzero.
At each point of the plane the equality holds in a punctured neighbourhood
by `punctured_ne`. Thus `MeromorphicAt.congr` transfers meromorphicity of
the quotient to the coefficient, regardless of the assigned values at zeros.
At $t$ the equality holds in a full neighbourhood and gives continuity.

For $L=p$ and $q=D$, choose one $t$ from the punctured neighbourhood
above. This proves `Models.Dotted` on the whole plane and allows a pole
at $s=0$.

## Composing the arrows

`Mixed.Cleared.comp` works before restriction to a curve. For consecutive
arrows $T_p,S_p$ with denominators $q,r$, use the three charts $U_p,V_p,W_p$
based at the origin of the full parameter space. Given an input $f$ and
an output functional $\ell$, put

\[
 x_p=V_p^{-1}T_p U_p f,\qquad
 y_p=\ell\circ W_p^{-1}\circ S_p\circ V_p.
\]

Smoothness of the induced representation gives an open subgroup $J$
fixing $f$. Chart equivariance for $K$ and intertwining by $T_p$ imply
that every $x_p$ lies in the $K\cap J$ invariants of the intermediate
fibre at the origin. This space is finite dimensional by admissibility.
Choose a basis $(v_j)$ and extend its coordinates to algebraic functionals
$c_j$ on the full fibre using a linear left inverse to the inclusion.
Then `finite_expansion` gives

\[
 \ell(W_p^{-1} S_p T_p U_p f)=y_p(x_p)=\sum_j c_j(x_p)y_p(v_j).
\]

Choose entire numerators $m_j,n_j$ for the two factors in each term.
The finite sum $\sum_j m_j n_j$ is entire and equals $qr$ times the
composite coefficient wherever $qr\ne 0$.

## The auxiliary line

In `Mixed.Models.continues`, the left path goes through $P_1,P_0$ and
the right path through $wP_2,wP_1$. Applying the composition lemma twice
on each side gives denominators $d^2 D$ and $d^3$, respectively. Fix
$p=p(s)$ with $D(p)\ne 0$. Both denominators are nonzero at $p$.
The entire curve $L(z)=i\operatorname{Im}p+z\operatorname{Re}p$ satisfies
$L(1)=p$ by [`through_one`](UpperRectangleProof.md).

For the input and output charts $U,W$ of the rectangle, use
$U_{L(z)}U_{L(1)}^{-1}$ and $W_{L(1)}W_{L(z)}^{-1}$.
These put both coefficients in the fibres at $z=1$ as required by
[`Rectangle.Continues`](UpperRectangle.md). Applying the restriction
lemma at $t=1$ to each path proves meromorphicity on the plane and
continuity at $1$.

This is a sufficient condition for the continuation and specialization in
Steps 1 and 2 of Theorem 6.5.1, p. 115, in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The denominator presentations and chart hypotheses are inputs. Equality
of the two paths from tempered multiplicativity is a separate argument in
[`upperRectangle`](UpperRectangleProof.md).
