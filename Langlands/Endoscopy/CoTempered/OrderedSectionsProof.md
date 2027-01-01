# Transport of packet sections and the Levi extension

`orderedSections` proves [`OrderedSectionsStatement`](OrderedSections.md).
Fix a chart $C$ and write
$\theta(x)=k e(x) k^{-1}$, where $k=C.k$. For a smooth complex
representation $X$ of $L$, let $I(X)$ denote pullback along $m:M\to L$
followed by normalized induction from $P$ to $G$.

## Changing coordinates

The chart identifies the parabolics through $\theta$, while the packet
induction carries the action pulled back along $e$. The map `shift`
relates these actions for any complex representation $\rho$ of $H$. Its linear
equivalence is $\rho(k)$, with inverse $\rho(k^{-1})$. It intertwines
the two actions because

$$
\rho(k)\rho(e(x))=\rho(\theta(x))\rho(k).
$$

Apply `shift` to the packet induction, where $\rho(k)$ is right
translation by $k$. Next, `GroupTransport.subgroupEquiv` restricts
$\theta$ to an isomorphism from $P$ onto $A.P$ using `C.parabolic`.
For $p\in P$ and $q=\theta(p)$, the equations `C.half` and
`C.projection` give equality of the two inducing actions

$$
A.\mathrm{half}(q)\,X(A.\mathrm{project}(q))
=\delta_P^{1/2}(p)\,X(m(d.\mathrm{projection}(p))).
$$

Thus `Induction.precomposeSmoothInducedGroupEquiv` transports the
translated section by precomposition with $\theta$. The action equality
preserves covariance, and the inverse image of an open right stabilizer
stabilizes the new section. Precomposition with $\theta^{-1}$ gives the
inverse of this second map. The composite `readSections` is the desired
$G$-equivalence $b_X$ to $I(X)$, with evaluation formula

$$
(b_X f)(x)=f(\theta(x)k)=f(k e(x)).
$$

## The self-map

For a packet operator $T$ at a lift $w$, write $X_w$ for pullback by
`w.act.symm`, $N$ for `T.normalized` and $a:X_w\simeq X$ for the
extension. By `ParabolicModel.Operator.selfMap`, the extension acts by
postcomposition on $Nf$. The map $I(a)$ acts on values by the same
linear map. Consequently

$$
(b_X(T.\mathrm{selfMap}\,f))(x)
= a\big((Nf)(\theta(x)k)\big)
= \big(I(a)(b_{X_w}(Nf))\big)(x).
$$

In the `self` field of `comparison` the two sides agree by definition
after passing to the underlying functions and evaluating at $x$. This argument uses the
supplied chart and operator and requires no analytic properties of $N$.
