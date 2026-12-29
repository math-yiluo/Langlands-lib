# Cocycles modulo coboundaries by restriction of forms

Use the [coefficient sequence](CocycleSplittingCoordinates.md)
$0\to U^G\xrightarrow{i} V^G\xrightarrow{\partial} D$ with $U=A\otimes D$
and $V=S\otimes D$. For a module $B$ over the lifted integers,
`restrictForm` sends $f:V^G\to B$ to $f i$. For $\varphi:U\to B$,
`formOfTensor` sends $v\in V^G$ to $\varphi$ of the first coordinate of $v$.
Its restriction is $\varphi|_{U^G}$ by `first_include`.

Suppose $B$ is divisible over $\mathbb Z$. `extendLinear` factors a linear
map through any linear map whose kernel it kills. The proof passes to the
quotient by this kernel and extends along the resulting injection by Baer's
criterion. `linearOfAdd` expresses automatic linearity over lifted integers.
Applying this to $U^G\hookrightarrow U$ proves `exists_restrictForm`, so
every form on $U^G$ is a restriction.

Suppose also that $D$ is free as a module and the class of $c$ satisfies
`Tate.IsTateClass`. For $f,h:V^G\to B$, `restrictForm_eq_iff` says
$f i=h i$ exactly when there is a linear $b:D\to B$ such that
$$
 f(p(x,d))-h(p(x,d))=b(\bar x^{-1}d)-b(d)
$$
for all extension elements $x$ and vectors $d$. Indeed equality on $i$
allows $f-h$ to factor through $\partial$. Evaluating on the
[norm symbols](CocycleSplittingPairing.md) gives the formula. Conversely
`normSymbol_ext` makes the formula imply $f-h=b\partial$, which vanishes
on $i$. Together with `existsUnique_normSymbol_lift` this describes the
algebraic cocycle classes for the contragredient action.

Two calculations give the evaluation formulas. For $a\in A$,
`normSymbol_inl` gives $p((a,1),d)=i(N(a\otimes d))$ by equivariance.
For $x=(a,t)$, `formOfTensor_normSymbol` evaluates `formOfTensor` at
$p(x,d)$ as
$$
 \sum_{g\in G}\varphi\big((g(a)c(g,t))\otimes gd\big).
$$
This follows by expanding the norm and using the splitting action on the
first coordinate. The product inside the tensor denotes addition in the
additive copy of $A$.
