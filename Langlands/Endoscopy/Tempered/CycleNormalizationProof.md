# Proof of the Whittaker normalization on a cycle of general linear blocks

The theorem `Langlands.Endoscopy.Tempered.cycleNormalization` proves
`Langlands.Endoscopy.Tempered.CycleNormalizationStatement` in all its universes.
The extension is the one of `Langlands.Endoscopy.Tempered.cycleExtension` in the
product coordinates, transported to $\pi$; its twisted trace is transported in the
same way as in `Langlands.Endoscopy.Tempered.principalBlock`. The invariance of the
Whittaker functionals is the computation outlined in the Markdown page of the
statement. The single-block identity is one of the hypotheses collected in
`IsGLCycle`, and no transfer or orbital integral is used.

Write $G=\mathrm{GL}_n(E)$, $\theta$ for `cycleTwist σ hσ n t`, $s$ for
`finRotate (m + 1)` and $P=\rho^{\otimes(m+1)}$ for `FiniteTensor.external` of $m+1$
copies of $\rho$ on $W=V^{\otimes(m+1)}$. The hypothesis `IsGLCycle` supplies the
topological group isomorphism $\alpha\colon H\to G^{m+1}$ with
$\alpha_*\nu=\mu^{m+1}$, an equivalence $e_\pi$ from $\pi$ to $P\circ\alpha$, the
extension $T$ of $\rho$ for $\theta$, the subgroup $U$ with character $\chi$, the
nonzero functional $\omega$ spanning the $(U,\chi)$-functionals of $\rho$ with
$\omega\circ T=\omega$, the axes $U\to N$, and the relation `Single`. The
hypothesis that $T$ is the identity when $t=0$ is not used.

## The extension

Put $\eta'=\alpha\circ\eta\circ\alpha^{-1}$, an automorphism of $G^{m+1}$. The
hypothesis on $\eta$ applied to $\alpha^{-1}g$ gives
$(\eta' g)_i=g_{s(i)}$ for $i<m$ and $(\eta' g)_m=\theta(g_{s(m)})$, which is the
hypothesis of `CycleExtensionStatement`. Its proof `cycleExtension` applied to
$\mu$, $\rho$, $\theta$, $T$, $m$ and $\eta'$ gives an extension $A'$ of $P$ for
$\eta'$ with
$$
A'\Bigl(\bigotimes_i x_i\Bigr)=\bigotimes_i y_i,\qquad
y_i=x_{s(i)}\ (i<m),\quad y_m=T\,x_{s(m)},
$$
together with the trace identity for `CycleMatch` recalled below.

Let $A=e_\pi^{-1}\circ A'\circ e_\pi$. For $h\in H$ and $y\in X$, three uses of
the intertwining property give
$$
e_\pi^{-1}A'e_\pi\,\pi(h)y=e_\pi^{-1}A'P(\alpha h)e_\pi y
=e_\pi^{-1}P(\eta'\alpha h)A'e_\pi y=e_\pi^{-1}P(\alpha\eta h)A'e_\pi y
=\pi(\eta h)\,e_\pi^{-1}A'e_\pi y,
$$
using $\eta'(\alpha h)=\alpha(\eta h)$. So $A$ is
`Representation.Equiv.mk` of this linear equivalence, an extension of $\pi$ for
$\eta$.

## Totality and values

`cycleExtension`, applied to the relation `Single`, which is total and has the
twisted distribution of $T$ as its values by hypothesis, gives that
`CycleMatch μ m Single` is total and that its values are those of the twisted
distribution of $A'$ for the product measure $\mu^{m+1}$. The relation `Match`
on $H$ is equivalent to `CycleMatch μ m Single` on the transported test
$f\circ\alpha^{-1}$ (`Hecke.TestFunction.pullback α.symm.toHomeomorph f`), so
`Match` is total.

For the values, let `Match f z`. Conjugation by $e_\pi$ carries $A$ to $A'$, so
`BaseChange.twistedDistribution_eq_of_equivalent` identifies the twisted
distribution of $A$ on $\pi$ with that of $A'$ on $P\circ\alpha$, which is
admissible by `isAdmissible_comp_continuousMulEquiv`.
`BaseChange.twistedDistribution_comp_equiv` changes variables along $\alpha$:
$$
\Theta_{\nu,\pi,A}(f)=\Theta_{\nu,P\circ\alpha,A'}(f)
=\Theta_{\alpha_*\nu,P,A'}(f\circ\alpha^{-1}).
$$
Since $\alpha_*\nu=\mu^{m+1}$, the last value is the twisted distribution for the
product measure (a private lemma: equal measures give equal twisted
distributions), and it equals $z$ by the value clause of `cycleExtension`.

## Whittaker functionals

Let $\Omega$ be an $(N,\psi)$-functional of $\pi$ and
$\Omega'=\Omega\circ e_\pi^{-1}$ on $W$. Choose $y_0$ with $\omega(y_0)\ne0$
(possible since $\omega\ne0$) and put $w=\omega(y_0)^{-1}y_0$, so $\omega(w)=1$.

*Slices.* Fix $x\in V^{m+1}$ and an index $i$, and let
$\ell(z)=\Omega'(\bigotimes_j x^{(i\mapsto z)}_j)$, where $x^{(i\mapsto z)}$ is
$x$ with its $i$-th input replaced by $z$ (`Function.update`); $\ell$ is the
composite of $\Omega'$ with `MultilinearMap.toLinearMap` of `PiTensorProduct.tprod`.
For $u\in U$, $\alpha(\mathrm{axis}_i(u))$ is $u$ in coordinate $i$ and $1$
elsewhere, so by `FiniteTensor.external_tprod`
$$
\bigotimes_j x^{(i\mapsto\rho(u)z)}_j=P\bigl(\alpha(\mathrm{axis}_i u)\bigr)
\bigotimes_j x^{(i\mapsto z)}_j .
$$
Applying $e_\pi^{-1}$, which carries $P\circ\alpha$ to $\pi$, and the equivariance
of $\Omega$ under $N$ gives
$\ell(\rho(u)z)=\psi(\mathrm{axis}_i u)\,\ell(z)=\chi(u)\,\ell(z)$. So $\ell$ is a
$(U,\chi)$-functional of $\rho$, hence $\ell=c\,\omega$ for some $c\in\mathbb C$.
Evaluating at $w$ gives $c=\ell(w)$, that is
$$
\Omega'\Bigl(\bigotimes_j x^{(i\mapsto z)}_j\Bigr)
=\Omega'\Bigl(\bigotimes_j x^{(i\mapsto w)}_j\Bigr)\,\omega(z).
$$

*Product formula.* A private lemma deduces from the slice identity that
$$
\Omega'\Bigl(\bigotimes_i x_i\Bigr)=c_\Omega\prod_i\omega(x_i),\qquad
c_\Omega=\Omega'(w\otimes\cdots\otimes w).
$$
It proves, by induction over finite sets $S$ of indices (`Finset.induction_on`),
that the tensor whose $i$-th input is $x_i$ for $i\in S$ and $w$ otherwise has
value $c_\Omega\prod_{i\in S}\omega(x_i)$. Adding an index $j\notin S$ replaces
the input $w$ at $j$ by $x_j$, and the slice identity at $j$ multiplies the value
by $\omega(x_j)$. The case $S$ the whole index set is the formula. Nothing is
assumed about $c_\Omega$, which may be zero.

*Invariance.* On a pure tensor,
$$
\Omega'\Bigl(A'\bigotimes_i x_i\Bigr)=c_\Omega\prod_i\omega(y_i)
=c_\Omega\prod_i\omega(x_{s(i)})=c_\Omega\prod_i\omega(x_i)
=\Omega'\Bigl(\bigotimes_i x_i\Bigr),
$$
using $\omega\circ T=\omega$ at the last index and reindexing the product along
the bijection $s$ (`Equiv.prod_comp`). Two linear functionals on $W$ that agree
on pure tensors are equal (`PiTensorProduct.ext`), so $\Omega'\circ A'=\Omega'$.
Evaluating at $e_\pi y$ gives $\Omega(Ay)=\Omega(e_\pi^{-1}A'e_\pi y)
=\Omega'(e_\pi y)=\Omega(y)$ for every $y\in X$, so $\Omega\circ A=\Omega$.
