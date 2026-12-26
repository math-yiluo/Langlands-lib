# A trace bound for the Jacobian

Let a finite group $G$ act on a Dedekind domain $B$ over a domain $A$,
with `IsGaloisGroup G A B` and $B$ torsion free over $A$. Let $q$ be a maximal
ideal over $p\ne 0$, and write $e=e(q/p)$. Suppose $x\in B^n$ has trivial
stabilizer and all its conjugates have the same image under a polynomial
map $f$ in $n$ variables with $n$ components over a field of coefficients
acting on $B$. Denote the Jacobian determinant at $x$ by $J$.

`jacobian_trace_bound` proves $q^e\mid q(J)$. The proof uses the sum
$$
\operatorname{orbitTrace}(x,H,c)=\sum_{g\in G} H(gx)g(c)
$$
for a polynomial $H$ over $B$. If every conjugate of $c$ belongs to $q$,
the sum lies in $pB$. For a constant polynomial this follows because
$\sum_g g(c)$ is invariant and in $q$, hence is the image of an element
of $p$. Addition preserves the claim. Multiplying a polynomial by $X_i$
replaces $c$ by $x_i c$, whose conjugates still lie in $q$.

Factor $pB=q^e I$ with $I\ne 0$. For $e>0$ and $c\in q I$ we have
$c^e\in pB$, so every conjugate of $c$ lies in $q$. Choose the polynomial
from `jacobianSeparator_exists`. In the sum above only the identity term
survives. Thus $cJ\in pB$ for every $c\in qI$. Cancelling $I$ from
$q I (J)\subseteq q^e I$ gives the bound. For $e=0$ the divisibility is
immediate.

If $A$ is also Dedekind, `jacobian_ramification_le_two` applies when
$a\in p\setminus p^2$ has image divisible by $J^2$. Squaring the divisibility
and using this hypothesis yields $q^{2e}\mid q^2(a)B$. Extension of ideals
multiplies the order of $a$ by $e$, hence $2e\le 2+e$ and $e\le 2$.
