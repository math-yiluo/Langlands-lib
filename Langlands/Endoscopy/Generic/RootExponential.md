# Leading arguments of root characters near the identity

`RootExponentialStatement` treats the four cases in
[`SimultaneousTransfer.rootArgument`](../SimultaneousTransfer/Bifactor.md).
It gives the local analytic comparison for an individual character in a
root product. The motivation is descent of transfer factors to the Lie
algebra, as in Varma, *On descent and the generic packet conjecture*,
Proposition 3.21, p. 125. The calculation deals only with the supplied
root arguments. It leaves the choice of root data, comparison of the
cohomological terms and absolute normalization separate.

Let $K$ be a complete nontrivially normed ultrametric field of
characteristic zero. Fix a continuous character
$\chi:K^\times\to\mathbf C^\times$ and a base norm value $z\in K^\times$.
Write $L(c,d,y)=c$ if $c\ne0$ and $L(0,d,y)=dy$ (`rootLeading`). For a
type flag $b$, dual norm $s\in\mathbf C^\times$ and $a\in K^\times$,
`rootLinearArgument` is the right column below.

| Condition | Argument at $w=z\exp x$ | Leading argument at $y$ |
| --- | --- | --- |
| $s=1$ | $1$ | $1$ |
| $b$ false and $s\ne1$ | $(w-1)/a$ | $L(z-1,z,y)/a$ |
| $b$ true and $s=-1$ | $w+1$ | $L(z+1,z,y)$ |
| $b$ true and $s\ne\pm1$ | $(w^2-1)/a$ | $L(z^2-1,2z^2,y)/a$ |

For all sufficiently small **nonzero** $x\in K$, the element $w$ is a
unit and every argument in the middle column is nonzero. Whenever
$x=t^2y$ with $t\in K^\times$ and $\chi(t)^2=1$, the corresponding
leading argument is nonzero and the two arguments have the same
$\chi$-value. The neighborhood depends only on $z$ and $\chi$ in the
given field. There is no restriction on the residue characteristic.

This follows from differentiating the numerators at zero. Each has a
nonzero constant term or a simple zero. Its quotient by the leading term
tends to one, where the character is locally constant.
