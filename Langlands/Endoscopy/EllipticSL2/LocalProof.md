# Reading the rational class from one matrix entry

`Langlands.Endoscopy.EllipticSL2.localStatement` proves
[LocalStatement](Local.md). Write $E=F(\eta)$ for the quadratic field
with $\eta^2=d$ nonsquare, $N=N_{E/F}(E^\times)$ and $\kappa$ for
`normSign E`, which takes the value $1$ on $N$ and $-1$ elsewhere.
The proof first identifies the sign of the upper-right entry ratio with
the sign of a transporter determinant. This step works before imposing
the local hypothesis that $N$ has index two.

## The first row of the transporter

Let $z=a+b\eta$ have norm one and $b\ne 0$. Suppose

$$
 \gamma=\begin{pmatrix}a&b\\db&a\end{pmatrix},\qquad
 g=\begin{pmatrix}x&y\\u&v\end{pmatrix}\in\mathrm{GL}_2(F),\qquad
 \delta=g\gamma g^{-1}=\begin{pmatrix}p&q\\r&s\end{pmatrix}.
$$

In `entry_of_transporter` the first row of $g\gamma=\delta g$ gives

$$
 xa+ydb=px+qu,\qquad xb+ya=py+qv.
$$

Multiplying the first equation by $y$ and subtracting $x$ times the
second eliminates $p$. Dividing by $b$ gives

$$
 \frac{q}{b}\det g=x^2-dy^2=N_{E/F}(x+y\eta).
$$

If $x+y\eta$ were zero, both entries in the first row would vanish,
contradicting $\det g\ne0$. Thus $x+y\eta$ is a unit of $E$, so the
right side is a unit of $F$ and $q\ne0$. Since the product of $q/b$
and $\det g$ belongs to $N$, each belongs to $N$ exactly when the other
does. This proves $\operatorname{classSign}_z(\delta)=\kappa(\det g)$ directly by
subgroup cancellation.

## From determinants to the two classes

`localClasses_of_index` assumes characteristic zero and $[F^\times:N]=2$.
In `quotient_sign`, `mulEquivOfPrimeCardEq` gives an isomorphism
$e:F^\times/N\simeq\mathbb Z^\times$ because the groups have the same
prime order. Injectivity and preservation of the identity force
$e([t])=1$ exactly for $t\in N$. The only remaining value is $-1$,
so the complex value of $e([t])$ is $\kappa(t)$.

By [conjugacy](ConjugacyProof.md), every element of the trace fibre
admits a transporter $g$ as above. The label $[\det g]$ is independent
of the choice, and equality of labels is equivalent to conjugacy in
$\mathrm{SL}_2(F)$. The first-row calculation identifies the entry sign
with this label followed by $e$ and the inclusion into $\mathbb C$.
Both maps are injective, so equality of entry signs detects precisely
rational conjugacy.

The matrix `scaled z t` has the same diagonal as $\gamma$ and upper-right
entry $tb$. Thus it has the same trace and sign $\kappa(t)$ by
`sign_of_entry`. The base point has sign $1$. For any $t\notin N$ the
scaled point has sign $-1$, so each member of the fibre is conjugate to
exactly one of the two. The explicit inverse formula in $\mathrm{SL}_2$
gives upper-right entry $-b$ for $\gamma^{-1}$ and hence sign $\kappa(-1)$.

## The local inputs

For a nonarchimedean local field of characteristic zero, the extension
$E/F$ is quadratic and Galois. The theorem
[index_range_norm_eq_two](../../ClassFieldTheory/Local/QuadraticNormIndex.md)
gives the required index. The involution taking $\eta$ to $-\eta$ and
the identity $\eta^2=d$ give the hypotheses of
[normSign_eq_hilbertSymbol](../../ClassFieldTheory/Local/HilbertSymbol.md),
which identifies $\kappa(t)$ with the complex value of $(d,t)_F$.

Over $\mathbb R$, nonsquareness implies $d<0$. In `real_norm_range`,
$x^2-dy^2$ is nonnegative and is nonzero for a unit. Conversely every
positive $t$ is $x^2$ for some nonzero $x$, hence is the norm of
$x+0\eta$. Thus $N$ is the positive subgroup, of index two by
`Units.index_posSubgroup`, and $\kappa$ is the ordinary sign.
For $d=-1$ the point $z=0+\eta$ has norm one. By the inverse criterion
of `conjugacy`, its matrix and its inverse would be rationally conjugate
exactly if $-1$ were a norm, which positivity excludes.

## Source conventions

T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
§2.2, pp. 52–54, gives the determinant sequence, the local index and
(2.2.1) on p. 53, then the inverse criterion on p. 54
(`singapore-endoscopy-beyond-2024`, PDF pp. 65–67, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
The norm image in the index calculation is taken from $E^\times$ as in
the exact sequence.

J.-P. Labesse and R. P. Langlands, *L-indistinguishability for SL(2)*,
§2, pp. 729–731, give the determinant character and off-diagonal entry
formulas (`labesse-langlands-1979-l-indistinguishability-sl2`, PDF pp. 4–6,
SHA-256 `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`).
Taking $\tau=\eta$ and reversing their ordered basis $(1,\tau)$ puts $b$
in the upper-right position. Their conjugation uses $g^{-1}\gamma g$.
Replacing $g$ by its inverse leaves the determinant character unchanged
because the character has order two.
