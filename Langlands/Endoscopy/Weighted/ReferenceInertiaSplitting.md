# Splitting an extension over the integer degree map

This is an auxiliary calculation for evaluating a reference cup in the normalization problem of Mœglin–Waldspurger I.6.3 (13), p. 164. It applies to ordinary group cohomology with an integer degree map, as in the case of the Weil group. A full profinite degree group would require a separate argument.

Let $f$ be a multiplicative two-cocycle. `InertiaSplitting` specifies a homomorphism from the acting group to the integers and a lift $\phi$ of one. It requires $f(i,g)=f(g,i)=1$ when $i$ is in the kernel. The action on the coefficient module is allowed to be nontrivial.

In the extension of `WeylCup`, write $s$ for the section of scalar coordinate one. Its restriction to the kernel is multiplicative. The two mixed identities give $s(i)s(g)=s(g)s(g^{-1}ig)$. Hence the lifts of kernel elements can be moved across any integral power of $s(\phi)$, including negative powers. For an element $g$ of degree $n$, `split` takes $s(\phi)^n s(\phi^{-n}g)$. Moving the kernel element across the next power and comparing projections proves multiplicativity. The inverse scalar coordinate of this splitting has coboundary $f$.
