# Comparing differences on a residue fibre

The estimates here isolate an elementary consequence of a cotangent
spanning condition used in the construction of tame parameters. Let
$A$ be an algebra over a commutative ring $R$ with a nonnegative
real-valued multiplicative valuation $v$. Write $x,y,z$ for sections
$A\to R$ and suppose that the differences of both $y$ and $z$ from
$x$ have value less than one on every element of $A$.

If $v(y(a)-z(a))\le c$ for all $a$ with $c>0$, the difference on
$(\ker x)^2$ has value strictly less than $c$. For a product of two
elements of $\ker x$, write the difference as
\[
 y(a)(y(b)-z(b)) + (y(a)-z(a))z(b).
\]
The outside factors have value strictly less than one. Induction on
the ideal product extends the estimate to finite sums. Applying it
to the error in a linear expression for $a-x(a)$ modulo $(\ker x)^2$
gives `parameter_error_lt`.

For `parameter_bound` suppose in addition that $v$ is bounded by one
on $R$, that $A$ has finite type and that the $f_i-x(f_i)$ span
$\ker x$ modulo its square over $R$. There is a largest value of
$v(y(b)-z(b))$. Indeed, take the maximum on a finite set of algebra
generators enlarged by zero. Induction on the generated subalgebra
extends this bound to all elements using the same product identity.
If that maximum exceeds the given coordinate bound $c$, it is
positive. Apply `parameter_error_lt` at the maximum to an element
attaining it. The linear term has value at most $c$ and the error
has value below the maximum, contradicting the ultrametric inequality.
This argument allows $c=0$ and requires no discreteness.
