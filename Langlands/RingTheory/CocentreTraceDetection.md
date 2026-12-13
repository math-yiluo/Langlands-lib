# Detecting powers in the additive cocentre by matrix traces

Let $A$ be a unital algebra over a field $K$ of prime characteristic $p$
and fix a natural number $d<p$. For a $K$-algebra $B$, write $J_d(B)$
for `boundedMatrixKernel K B d`, the intersection of kernels of surjective
$K$-algebra maps $B\to M_k(K)$ with $k\le d$.

`TwistedCocentre.exists_pow_mk_eq_zero_of_trace_eq_zero` assumes that for
every nonzero quotient $B$ of $A$ each element of $J_d(B)$ is nilpotent.
If $a\in A$ has trace zero in all the indicated matrix quotients of $A$,
then $a^{p^n}$ is a sum of additive commutators for some $n\ge 0$.

## Argument

This deduction uses minimal quotients from `CocentrePowerQuotient` and
the alternating products in `CapelliTrace`. The trace of a representation
factors through the additive cocentre. Conversely, in a nonempty square
matrix algebra, each matrix has the same class as its trace times a fixed
diagonal matrix unit, by writing each matrix entry as a product of two
single-entry matrices and reversing them. Thus trace zero persists under
raising matrices to $p^n$ by the cocentre Frobenius. The empty matrix case
is immediate.

Suppose all the power classes are nonzero. Pass to a minimal quotient $B$
preserving this condition, retaining the notation $a$ for the image. Each
nonzero two-sided ideal contains a representative of some power class, so
there is no nonzero nil ideal. In particular $J_d(B)=0$. Choose the largest
size $m\le d$ of a full matrix quotient. These quotients of sizes up to $m$
separate elements, and $m>0$ since $B$ is nonzero.

Choose a Capelli product $w=L(x)$ in $m^2$ slots whose image in a chosen
quotient of size $m$ has trace one, lifting matrix units. Write $F(y)$ for
the sum over inserting $yx_i$ in place of $x_i$ in one slot. There is a
fixed $t\in B$ with $[ty]=[F(y)]$ for all $y$. For each full matrix quotient
$\rho$ of size $k\le m$ we have
\[
 \rho(F(y))=k\operatorname{tr}(\rho(y))\rho(w).
\]
Pairing with arbitrary matrices by trace and using surjectivity shows
$\rho(t)=k\operatorname{tr}(\rho(w))1$. Hence $t$ is central by separation,
and nonzero since $0<m<p$.

Minimality now gives $[a^{p^n}]=[tb]$ for some $n,b$. Put
$y=t^{p-1}b^p$. In each of these matrix quotients $tb$ has trace zero.
Where the scalar $\rho(t)$ is zero, $\rho(y)=0$. Else $\rho(b)$ has trace
zero and so does its $p$-th power. Consequently $\rho(F(y))=0$ everywhere
and $F(y)=0$. Applying Frobenius once more gives
$[a^{p^{n+1}}]=[(tb)^p]=[ty]=[F(y)]=0$, a contradiction.
