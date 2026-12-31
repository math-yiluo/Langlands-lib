# Restriction to the kernel of the ambient twisted height

For a rational parabolic pair $A$ with Levi inclusion $m:M\to G$, `supportHeight A θ` is the group homomorphism
$$
 M(F)\longrightarrow \operatorname{im} H_\theta,\qquad x\longmapsto H_\theta(m(x)),
$$
written multiplicatively on the target. Here $H_\theta$ evaluates the local height on the $\theta$-fixed rational characters of $G$. This definition uses an ordinary Levi and works even if $\theta$ moves it. `supportHeight_transport` proves invariance under `Transport` by invariance under inner automorphisms and the defining fixed-character condition.

## Criterion

Write $U$ for the kernel. Assume finite geometric outer order of $\theta$. Consider characters $\xi_i:M(F)\to\mathbb C^\times$ factoring through the rational character valuation. For each $i$ let $B_i$ consist of automorphisms allowed by `Transport`, including at least one induced by $\operatorname{Int}(g)\theta$. Suppose each central cocharacter of $M$ fixed by all of $B_i$ becomes central in $G$. Finally take two fixed functions $c,\omega$ on $M(F)$ with values in $\mathbb C^\times$. Assume that for central points $x$ and $\beta\in B_i$,
$$
 (c\xi_i)(\beta x)\in\{(c\xi_i)(x),\,\omega(x)(c\xi_i)(x)\}.
$$
Then `finite_kernel_restrictions` proves that only finitely many restrictions $\xi_i|_U$ occur. The centrality hypothesis isolates the input needed from a study of stabilizers of inducing representations.

## Proof

`ShearRepresentation.Gm.uniformizerPoint` is the multiplicative-group point of the chosen order-one uniformizer. A fixed central cocharacter whose composite with $m$ is central there has $\theta$-fixed composite, since inner conjugation on the composite is trivial. Suppose its evaluation at the uniformizer maps to a point $y$ with twisted height zero. Every rational character of $G$ is periodic under $\theta$. Indeed, a power of $\theta$ acts trivially on the split component by geometric innerness and faithful base change, and restriction of rational characters to this component is injective by `characterRestriction`. The sum over a period is invariant. At $y$ all terms in this sum have the same logarithmic value, so each has value zero. The rational character valuation of $y$ is thus trivial. The cocharacter factors through the split component. Injectivity of the valuation on its uniformizer section forces the corresponding lattice element to vanish, giving $y=1$. Cancelling $m$ gives `fixedKernel_of_central`.

For $x\in U$, `splitComponentLattice` applied to $M$ gives a positive power $x^n$ with the same valuation as the uniformizer evaluation of a central cocharacter of $M$. The two have equal ambient height by restriction of rational characters. Thus the evaluation belongs to $U$. By `finite_central_values` in `PrimitiveCentral` the values of the characters on it form a finite set. Each $\xi_i(x)$ is an $n$-th root of one of these values, proving pointwise finiteness.

The image of $U$ in the valuation lattice is finitely generated since the lattice is a finite $\mathbb Z$-module by `rationalCharacterLattice` and `rationalImage_moduleFinite`. Choose lifts in $U$ of finitely many generators. A tuple of values on these lifts determines the restriction, since the image of the equalizer of two characters agreeing on them contains all generators and both characters factor through the valuation. There are only finitely many tuples.
