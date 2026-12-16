# Counting the special lifts of an even orthogonal parameter

`Langlands.Endoscopy.Real.orthogonalParameterFibre` proves
[`OrthogonalParameterFibreStatement`](OrthogonalParameterFibreStatement.md).
For both local L- and A-parameters the image is the set of linear classes
with an orthogonal representative of the prescribed determinant. Over
such a class the special lifts are the class of any one lift and its
reflection. They coincide exactly when the lift is outer-stable.

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.5, pp. 19–20,
give the A-parameter conditions and the one-or-two assertion. Appendix E.1,
pp. 195–196, distinguishes the two stability cases for discrete real
parameters using the disconnected dual group (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof below derives the stability criterion for the whole parameter
map without assuming discreteness or finiteness of a centralizer.

## Image of the standard map

In `expected_fibres` take $n=m+1$, a group $\Gamma$, a character
$\chi:\Gamma\to\mathbf Z^\times$ and a conjugation-invariant test $P$ on
$2n$-dimensional complex representations. Write $R_\varphi$ for the full
orthogonal realization `toFull` of a section and $r_\varphi$ for its
matrix realization `toGL`. The map `standardClass` sends the special
class $[\varphi]$ to the linear class of $r_\varphi$.

By [`orthogonalParity`](OrthogonalParityProof.md), `ForEvenO` holds for
$\rho$ exactly when some $r_\varphi$ is linearly equivalent to $\rho$.
The test specifies a nondegenerate invariant symmetric form and determinant
$\mathtt{complexSign}(\chi)$. The identity intertwiner gives the forward
inclusion of the image. Conversely, for a representative $\rho$ satisfying
both `ForEvenO` and $P$, transport $P$ to $r_\varphi$ along the given
intertwiner. The same intertwiner identifies their linear classes.

## Reflection and the two signs

Let $t=\mathtt{assemble}(1,-1)$ be the reflection. Conjugating
$R_\varphi$ by $t$ preserves its determinant. In `exists_reflection`,
the equivalence in [`orthogonalSection`](OrthogonalSectionProof.md)
therefore supplies a section $\tau$ with
$R_\tau=tR_\varphi t^{-1}$. Its transporter formula gives
`φ.Intertwines τ 1 (-1)`. By `orthogonalParity` the two matrix
realizations are linearly equivalent, so $r_\tau$ also passes $P$.

Write $\varphi(\gamma)=(c_\varphi(\gamma),\gamma)$ and let $\alpha$
denote `dualAction`. For $a\in\mathbf Z^\times$ take $\tau_a$ with
$c_{\tau_a}=\alpha(a)c_\varphi$. For $a=1$ use $\varphi$ itself, and for
$a=-1$ the transporter just obtained gives this equation for $\tau$.
In `translated_class_eq_iff`, equality of $[\tau_a]$ and $[\psi]$ means
that some $h\in\mathrm{SO}_{2n}(\mathbf C)$ intertwines the two sections
by multiplication with $(h,1)$. The right coordinates agree since both
sections project to $\gamma$. Equality of left coordinates reads

$$
 h\,\alpha(a)(c_\varphi(\gamma))
 =c_\psi(\gamma)\,\alpha(\chi(\gamma))(h)
 \qquad(\gamma\in\Gamma).
$$

This is exactly `φ.Intertwines ψ h a`. On the other hand,
`standardClass_eq_iff` uses `orthogonalParity` to characterize equality
of the linear classes by existence of such $h$ and *some* sign $a$.
Splitting the sign gives the set equality in `fibre_eq_pair`,

$$
 \mathtt{standardClass}^{-1}(\{[r_\varphi]\})
 =\{[\varphi],[\tau]\}.
$$

Taking $a=-1$ and $\psi=\varphi$ in the special class comparison gives
$[\tau]=[\varphi]$ exactly when `φ.Stable` holds. The displayed set is
finite. In the stable case `Set.ncard_singleton` gives cardinality one,
and otherwise `Set.ncard_pair` gives two.

Finally [`parameterConjugation`](../Parameter/ParameterConjugationProof.md)
supplies the invariance of `IsL` on `LSource` and of `IsA` on `ASource`,
including the boundedness condition in `IsA`. The characters `lSign` and
`aSign` pull the given character back from the Weil coordinate. These two
applications of `expected_fibres` give the asserted conjunction.
