# Unitary generation of isotropic square-zero elements

Let $O$ and $S$ be subalgebras of an algebra with involution $\sigma$. `ContainsUnitary` means that $S$ contains the central elements of $O$ and all unitary elements with both the element and its inverse in $O$. Suppose $O$ has a `CentralTraceOne` element $t$, so $t+\sigma t=1$ and $t-\sigma t$ is an integral unit.

`ContainsUnitary.square_zero_mem_of_or` shows that $x$ belongs to $S$ if $x,\sigma x$ belong to $O$, $x^2=0$, and either $\sigma(x)x=0$ or $x\sigma(x)=0$. This algebraic criterion applies to off-diagonal matrix units for an antidiagonal unitary form.

In the first case set $a=x-\sigma x$ and $b=x\sigma x$. Then $a^2=-b$ and $ab=ba=b^2=0$. Expanding both products shows that $u=1+a-tb$ is unitary. Recover $b=2-u-\sigma u$ and hence $a$ inside $S$. Applying the same argument to $tx$ and subtracting $\sigma(t)a$ gives $(t-\sigma t)x$. Its central coefficient has inverse in $S$. The second case follows by applying the first case and the skew difference calculation to $\sigma x$. No division by two is needed.
