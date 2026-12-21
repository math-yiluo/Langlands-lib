# A trace-zero obstruction at the real place

`SL2TraceZeroStatement` takes a nonzero complex function on
$SL_2(\mathbb R)$ whose right translates by $SO(2)$ lie in a
finite-dimensional space. It asserts that the **topological support**
contains a matrix $x$ of trace zero. The function can vanish at $x$.

At the same point the statement gives a matrix $A$ for conjugation
on traceless matrices in the coordinates
$$
H(v)=\begin{pmatrix} v_0&v_1\\v_2&-v_0\end{pmatrix},
\qquad xH(v)\operatorname{adj}(x)=H(Av).
$$
Here $\operatorname{adj}(x)=x^{-1}$ because $\det x=1$.
The polynomial asserted in Lean is
$$
\det((1+X)I-A)=X(X+2)^2.
$$

## Application to admissibility

This is a derived test of the independence argument on pp. 130–131
of Arthur, *A stable trace formula III. Proof of the main theorems*.
Take the split group over $\mathbb Q$ with trivial central data,
$S=\{\infty\}$ and the usual $SO(2)$. The Hecke space of
*A stable trace formula I. General expansions*, §1, pp. 13–16,
uses $K$-finite functions. Right finiteness alone suffices here.

To see the issue, apply the definition on pp. 15–16 to the displayed
polynomial. Its coefficient vector $(0,4,4,1)$ is rational and
integral at every finite place. Its first nonzero coefficient fails
to be a unit at $2$. Thus in this example no nonzero such test can
have admissible support. Even evaluation at the identity restricts to
zero, although the identity itself has admissible polynomial $X^3$.
This affects the independence step on the restricted space. The
coefficient identities require a separate argument in this case.
The Lean statement isolates the real support and matrix calculation.
