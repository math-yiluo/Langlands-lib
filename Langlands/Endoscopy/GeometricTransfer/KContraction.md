# Contraction with the integral dual of a lattice

The Weil term of the real pairing in Mœglin–Waldspurger I.2.3 motivates the following algebraic construction. In the application $V=\mathbb C^\times$ and $c$ is the restriction of a Weil cocycle to the complex units. The construction works for any commutative group $V$.

Let $M$ be a free abelian group of finite rank with integral dual $M^*$. For $c:V\to\operatorname{Hom}(M^*,\mathbb C^\times)$ and $a:M\to V$ homomorphisms, `contract` forms the product
$$E(c,a)=\prod_i c(a(e_i))(q_i)$$
on a basis and its dual. It is multiplicative in both arguments. For $a(m)=v^{q(m)}$ the product simplifies to $c(v)(q)$ by expansion of $q$ in the dual basis. Every $a$ is a product of such homomorphisms by expansion in the original basis, so this power rule characterizes the contraction uniquely (`contract_unique`).

For $p:M\to N$ between finite free lattices and $a:N\to V$, `contract_comp` proves
$$E(c,a\circ p)=E(\operatorname{dualMap}(p)\circ c,a).$$
The proof expands $a$ into powers and applies the power rule to each factor. In particular, when $c$ takes values in the kernel of the dual map the contraction is trivial on all such restrictions.
