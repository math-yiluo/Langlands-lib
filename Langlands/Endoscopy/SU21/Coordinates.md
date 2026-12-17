# Centered coordinates on the special unitary group in three variables

`Langlands.Endoscopy.SU21` uses fields $E/F$ in independent universes with
$E/F$ separable quadratic. Write $\bar x$ for `SU3Root.conjugation F E x`.
The centered coordinates and pairing use characteristic zero in $E$. The
construction needs no topology or choice of ramification type.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, printed p. 56 before Lemma 2.7.2 and pp. 59–61
from the definition of $G$ through the pivot $a$ in Proposition 2.7.4.
The PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The conjugations follow the displays in `2410.13504.tex` in
`agikms-2410-13504-v3`, lines 4164–4240 and 4320–4345.

## The group and its lift

`group F E` is the subgroup of $\mathrm{GL}_3(E)$ cut out by determinant one
and $\bar g^t Jg=J$, with
\[
 J=\begin{pmatrix}0&0&1\\0&-1&0\\1&0&0\end{pmatrix}.
\]
The subgroup proof uses reversal of products under conjugate transpose.
For inversion, multiply the form equation on the left by the conjugate
transpose of the inverse and on the right by the inverse. The definition
uses `SU3Root.gram` and `SU3Root.PreservesForm`.

`m F E a` is `SU3Root.diagonal` with entries
$(a,\bar a/a,1/\bar a)$. The lift `w F E` is `SU3Root.weylElement`, whose
matrix is $J$. Both use the determinant and form identities in the
quadratic root matrix development. `w_inv` holds by construction and
`w_pinned` multiplies the three signed simple reflection matrices
$\widetilde s_1\widetilde s_2\widetilde s_1$ entry by entry.

## The line and the root group

`TraceZero F E` uses the additive subgroup $c+\bar c=0$.
`mem_traceZero_iff` identifies it with the kernel of the field trace by
applying the injective field inclusion. `bar_traceZero` gives $\bar c=-c$.
`skewPart F z` is $(z-\bar z)/2$. The pairing `beta c e` is
$\operatorname{Tr}_{E/F}(ce)/2$, an element of $F$. Since conjugation fixes
$ce$, `beta_val` shows that its image in $E$ is $ce$ as required on p. 56.

For $b\in E$ and $c\in E_0$, `pivot b c` is $a=b\bar b/2+c$.
`parameter b c` supplies $(b,a)$ to `SU3Root.rationalParameters` using
$a+\bar a=b\bar b$. This equation proves `pivot_ne_zero` for $b\ne0$.
`chart` inverts this parametrization by taking the skew part of the second
entry. Thus `n b c`, obtained via `SU3Root.Parameters.embedding`, runs over
all upper unipotent matrices in the group by `upper_iff` and the image
theorem for that embedding. `n_entries` gives
\[
 n(b,c)=\begin{pmatrix}1&b&a\\0&1&\bar b\\0&0&1\end{pmatrix}.
\]
The multiplication theorem `n_mul` pulls back matrix multiplication along
the embedding. Expanding the new pivot in the root parameter law
$(b,a)(d,a')=(b+d,a+a'+b\bar d)$ gives
\[
 n(b,c)n(d,e)=n\left(b+d,c+e+\frac{b\bar d-\bar b d}{2}\right).
\]
The last summand is `skew F b d`, with trace zero by conjugation. These
are algebraic identities. No measure normalization enters them.
