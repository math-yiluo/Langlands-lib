# Splitting the quadratic principal series of SL₂

`Langlands.Endoscopy.SL2.quadraticSplit` proves `QuadraticSplitStatement F`.
Let $F$ be a nonarchimedean local field of characteristic zero with odd
residue characteristic, and let $\chi$ be a nontrivial quasicharacter of
$F^\times$ with $\chi^2=1$. Write $G=\mathrm{SL}_2(F)$, let $B$ be the upper
Borel with unipotent radical $N$, and put $I=\texttt{principalSeries}\ \chi\ 0$.
The proof first constructs a proper nonzero subrepresentation of $I$ and
an invariant positive definite form. It then uses the Jacquet module to
show that any decomposition into two nonzero summands gives the desired
irreducible pair.

## Admissibility and the invariant form

Write $n(x)$ and $\bar n(x)$ for the upper and lower unipotent elements,
$t_b=\operatorname{diag}(b,b^{-1})$, $c(x)=\texttt{chart}\ x=c(0)n(x)$,
and $m(b)=\chi(b)|b|$. The action $R$ is by right translation, and a
section satisfies $f(t_b n(u)g)=m(b)f(g)$. In the Bruhat decomposition,
$B c(x)=B\bar n(x^{-1})$ for $x\ne 0$. Thus the images of the compact
valuation ring under the two charts $c$ and $\bar n$ cover $B\backslash G$.
A translated test section taking value one at the identity has an open
stabilizer whose intersection with $B$ fixes one in the inducing line.
This gives smoothness of that line. Its admissibility and compactness of
$B\backslash G$ give admissibility of $I$ by
`Induction.smoothInduced_isAdmissible_of_compactSpace`.

Fix additive Haar measure $dx$. The form in `Quadratic.unitary` is

$$
  \langle f,h\rangle=\int_F \overline{f(c(x))}\,h(c(x))\,dx.
$$

Since $|\chi(b)|=1$, the product $D=\overline f h$ is a section with
trivial character and exponent one (`IsSection 1 1`). Its Borel factor
is $|b|^2$. For every such $D$, the chart identity for $x\ne0$ gives

$$
  D(c(x)c(0))=|x|^{-2}D(c(-1/x)).
$$

`Quadratic.weyl_density` uses `tateIntegral_to_additive` to transfer the
integral to multiplicative Haar measure with weight $|x|$. Invariance
under $x\mapsto -1/x$ gives equality of the two chart integrals and
preserves integrability. To establish integrability in the first place,
choose a test section $k$ with $k(c(0))=D(1)$. Both $k$ and
$D-R(c(0))k$ vanish at the identity, so `family` gives compactly supported
chart functions for them. The change of variables for $k$ now gives
integrability of $D$ on the chart.

The integral of $R(g)D$ is constant in $g$ by Borel covariance of
`intertwine`, the Weyl calculation applied to translates, and translation
invariance of $dx$. This proves invariance of the form. If $f$ is nonzero,
`section_ext` gives a point on the chart where $|f|^2$ is positive.
Continuity and positivity of Haar measure on nonempty open sets give
strict positivity of the integral.

## An endomorphism by subtraction at two scales

Choose $a\in F^\times$ with $\chi(a)\ne 1$. Define

$$
  \Delta_a f(x)=f(c(x))-m(a)f(c(ax)),\qquad
  L_a(f)=\int_F \Delta_a f(x)\,dx.
$$

The integral is taken after subtraction. Indeed, for $x\ne 0$ the
integrand equals

$$
  m(x^{-1})\bigl(f(\bar n(x^{-1}))-f(\bar n((ax)^{-1}))\bigr).
$$

Local constancy at the identity makes this zero outside a compact ball
(`Quadratic.gap_compact`). Continuity gives integrability, so $L_a$ is
linear. For the section $f_\phi=\texttt{test}\ \chi\ 0\ \phi$ attached to
a Schwartz–Bruhat function, additive Haar scaling gives

$$
  L_a(f_\phi)=(1-\chi(a))\int_F\phi(x)\,dx.
$$

For $t\in F$, the difference $f-R(n(t))f$ is a test section. Its chart
function $x\mapsto f(c(x))-f(c(x+t))$ has integral zero by
`integral_sub_translate_eq_zero`. The test formula therefore proves
$L_a(R(n(t))f)=L_a(f)$. For the torus, the chart identity gives

$$
  \Delta_a(R(t_b)f)(x)=m(b^{-1})\Delta_a f(b^{-2}x).
$$

The Haar factor $|b|^2$ yields $L_a(R(t_b)f)=\chi(b)^{-1}|b|L_a(f)$.
Consequently $(Af)(g)=L_a(R(g)f)$ has the required covariance for
$\chi^{-1}=\chi$. It inherits an open right stabilizer from $f$ and
commutes with right translation. `realizes_of` produces the intertwiner.

Take $\phi$ to be the indicator of a compact open neighborhood of zero.
Then $f_\phi(1)=0$ but $(Af_\phi)(1)\ne0$ by the test formula. Thus $A$
is non-scalar. Admissibility and `admissibleSchur_scalarEndomorphism`
rule out irreducibility of $I$.

## The summands and their Jacquet lines

`bruhatJacquet` shows that $I_N$ has dimension two. In particular $I$ is
nonzero, and failure of irreducibility gives a proper nonzero
subrepresentation $V$. The determinant-one locus is locally compact and
totally disconnected, so van Dantzig's theorem supplies compact open
subgroups inside every open subgroup. `admissibleUnitarySemisimplicity`
therefore gives a complement $W$, necessarily nonzero.

For either $U=V$ or $U=W$, `jacquetLine_of_isCompl` gives a line $U_N$
on which $t_b$ acts by $\chi(b)|b|$. The key point is that evaluation at
one is nonzero on each summand by right translation. Together the two
summands account for the two dimensions of $I_N$.

For an intertwiner $T:U\to I$, the linear functional $u\mapsto(Tu)(1)$
factors through $U_N$ by `Jacquet.map` and the evaluation functional of
`bruhatJacquet`. Since $U_N$ is a line, this functional is a scalar
multiple of evaluation on $U$. Applying the same equality to $R(g)u$
shows that $(Tu)(g)=c\,u(g)$ for every $g$, with a single scalar $c$
(`Quadratic.scalar_inclusion`).

Composing an endomorphism of $U$ with the inclusion now shows that all
endomorphisms are scalar. Admissibility and the invariant form restrict
to $U$, so it too is semisimple. `CyclicRestriction.isIrreducible_of_scalar_ends`
gives irreducibility. Finally, the composite of any intertwiner $V\to W$
with $W\hookrightarrow I$ takes values in both $V$ and $W$, hence is zero.
This proves the vanishing of all such intertwiners and completes the split.
