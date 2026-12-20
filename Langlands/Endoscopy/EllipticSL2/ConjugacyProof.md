# Determinants of transporters in an elliptic trace fibre

`Langlands.Endoscopy.EllipticSL2.conjugacy` proves
[ConjugacyStatement](Conjugacy.md). The parametrization follows T. Kaletha,
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, §2.2,
pp. 52–54, especially the exact sequence and (2.2.1) on p. 53
(`singapore-endoscopy-beyond-2024`, PDF pp. 65–67, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Let $F$ have characteristic zero and $E=F(\eta)$ with $\eta^2=d$ nonsquare
in $F$. Take $z=a+b\eta$ of norm one with $b\ne0$. In the convention of
[the matrix embedding](Matrix.md), write

$$
 \gamma=\begin{pmatrix}a&b\\db&a\end{pmatrix},\qquad
 \delta=\begin{pmatrix}p&q\\r&s\end{pmatrix}\in\mathrm{SL}_2(F).
$$

## A transporter over the ground field

Suppose $\operatorname{tr}\delta=\operatorname{tr}\gamma$. For either
matrix $A$, `shifted_det` gives
$\det(A-xI)=1-x\operatorname{tr}(A)+x^2$. For $A=\gamma$ this never
vanishes on $F$ by [det_embed_sub_scalar_ne_zero](RegularProof.md).
If $q=0$, taking $x=s$ would make $\det(\delta-sI)=0$. Thus $q\ne0$.

In `transporter_of_trace` the columns $(\delta-aI)e_2$ and $be_2$ form
an invertible matrix

$$
 G=\begin{pmatrix}q&0\\s-a&b\end{pmatrix},\qquad \det G=qb.
$$

The proof checks $G\gamma=\delta G$ entry by entry. For the first
column it uses $p+s=2a$ and $ps-qr=a^2-db^2=1$, which give
$pq+q(s-a)=qa$ and $rq+s(s-a)=(s-a)a+db^2$. The second column is
$b\delta e_2$ on both sides. Conversely, conjugation preserves trace
by `Matrix.trace_units_conj`. This identifies the fibre with the
$\mathrm{GL}_2(F)$-orbit.

Over any algebraically closed extension $K/F$, let $G_K$ be the image
of $G$ and choose $c\in K$ with $c^2=\det(G_K)^{-1}$. The matrix $cG_K$
still intertwines the two images and has determinant one. Conversely,
conjugacy in $\mathrm{SL}_2(K)$ gives equality of traces in $K$, which
descends by injectivity of $F\to K$ because trace commutes with scalar
extension. These arguments use independent universes for $F$ and $K$.

## Equality of labels

Set $N=N_{E/F}(E^\times)$. By [commute_toGL_embed_iff](RegularProof.md)
the full $\mathrm{GL}_2(F)$ centralizer of $\gamma$ consists of the
matrices $M_d(w)$ for $w\in E^\times$. By `det_matrix` their determinants
are exactly $N$. This is the norm image in the exact sequence on p. 53.

Suppose $\delta=g\gamma g^{-1}$ and $\delta'=k\gamma k^{-1}$.
`compare_transporters` uses the equivalence

$$
 h\delta'h^{-1}=\delta
 \quad\Longleftrightarrow\quad
 g^{-1}hk\text{ commutes with }\gamma.
$$

If $\det g$ and $\det k$ have equal classes modulo $N$, choose a
centralizing matrix $C$ with $\det C=(\det g)^{-1}\det k$. Then
$h=gCk^{-1}$ conjugates $\delta'$ to $\delta$ and has determinant one.
Conversely, a determinant-one conjugator in this direction gives
$C=g^{-1}hk$ with that determinant, so the two labels coincide.

`label_exists` chooses one transporter for each point of the fibre and
takes its determinant class. Applying the comparison to two transporters
of the same point proves the formula for every choice. Applying it to
two points proves that the fibres of the label are precisely the rational
$\mathrm{SL}_2(F)$ classes. For surjectivity, lift a coset to $t\in F^\times$
and use `Matrix.GeneralLinearGroup.det_surjective` to find $g$ of
determinant $t$. Then $g\gamma g^{-1}$ has determinant one, lies in the
trace fibre and has the prescribed label.

Finally `sign_transporter` checks $J\gamma=\gamma^{-1}J$ for
$J=\operatorname{diag}(1,-1)$ by the explicit inverse formula in
$\mathrm{SL}_2$. Comparing $I$ and $J$ shows that $\gamma$ and
$\gamma^{-1}$ are rationally conjugate exactly when $-1\in N$.
