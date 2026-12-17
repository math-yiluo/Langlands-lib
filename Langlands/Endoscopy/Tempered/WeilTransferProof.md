# Calculation of the regular transfer coefficient

`Langlands.Endoscopy.Tempered.weilTransfer` proves `WeilTransferStatement`.
It computes the product $c$ of the Fourier transfer factor and the
regular nilpotent transfer factor with orbit pairing one. This is the
scalar calculation in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Appendix D.3, Lemmas D.3.1–2, pp. 185–188,
used in D.4 on p. 189. The half-diagonal convention is on p. 190
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## The norm plane

Let $K$ be a nonarchimedean local field with $2\ne 0$, let $d,b\in K^\times$
and let $\chi$ be a nontrivial continuous unitary additive character of $K$.
Write $\gamma(\chi)$ for the index of $x\mapsto\chi(x^2)$ and
$d\chi$ for $x\mapsto\chi(dx)$. Then `normPlaneCharacter_index` writes
$\chi(x^2-dy^2)=\chi(x^2)\chi(-dy^2)$. Each factor is a character of second
degree. By `Theta.weilIndex_prod` and `Theta.weilIndexOne_scale_neg`, the
index of this product is
\[
 \gamma(\chi)\,\gamma(d\chi)^{-1}
   =\texttt{normalizedWeilIndex}(d,\chi)^{-1}.
\]
Replacing $\chi$ by $\chi(b\,\cdot)$ multiplies this value by $(d,b)$,
using `Theta.normalizedWeilIndex_scale` and the fact that an integer unit
is its own inverse. `rootRescalingLaw` extends the formula by induction
on the presentations. An unchanged character has sign one. Products
multiply signs and `Theta.weilIndex_comp_addEquiv` removes the two
independent coordinate changes. The induction also proves that the
characters remain of second degree.

## Cancellation

Fix the additive character $\psi$ over the characteristic-zero
nonarchimedean local field $F$. Write $\gamma,\gamma'$ for the indices
of $\psi\circ Q,\psi\circ Q'$ on the two root spaces, and evaluate all
epsilon functions at $\psi$. By the assumed decompositions of
$\beta(x,x)/2$ and its primed counterpart, `halfDiagonal_index_sum`
transports the product character on the toral and root spaces to each
ambient space and uses multiplicativity of the Weil index. The common
toral form has nondegenerate polar form, so its character is of second
degree and its index $t$ is nonzero. The two rescaling presentations and
splitting laws therefore give
\[
 c=\frac{t(\gamma\,ab)}{t(\gamma' a)}\,
 \frac{(\epsilon_T/\epsilon_{T'})\,b\Delta_{\rm opp}}{\Delta_{\rm opp}}.
\]
Here $a$ is the common root sign and $b$ is the excess root sign. The
opposite-splitting factor is nonzero by hypothesis. Cancelling it, $t$
and $a$, and using $b^2=1$, gives the first identity
\[
 c=\frac{\gamma}{\gamma'}\frac{\epsilon_T}{\epsilon_{T'}}.
\]
For the second identity, assume the two Kottwitz formulas
$\gamma=\epsilon_S/\epsilon_T$ and $\gamma'=\epsilon_S/\epsilon_{T'}$.
The common transferred torus factor $\epsilon_S$ cancels, leaving
$c=(\epsilon_{T'}/\epsilon_T)(\epsilon_T/\epsilon_{T'})=1$.
The epsilon functions take values in complex units, so these divisions
are legitimate. The geometric presentations, transfer-factor laws and
Kottwitz identities remain hypotheses as in the statement.
