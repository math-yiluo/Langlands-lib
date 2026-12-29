# Normalized left translations compose on smooth induced sections

`archimedeanLeftCocycle` proves
[`ArchimedeanLeftCocycleStatement`](ArchimedeanLeftCocycle.md) for smooth
normalized induction of a real reductive group. This is the conditional
translation identity of AGIKMS, arXiv:2410.13504v3, Lemma A.6.1, p. 151,
with the comparison of representatives on p. 153 and the scalar calculation
on pp. 153–156 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## The inverse defect and the central character

Write $z$ for `p.z` in `p : Product a b w`. The Library and the paper put
the correction on opposite sides of the equality of representatives. In
our notation their conventions are respectively
\[
  \tilde w=\tilde b\tilde a z, \qquad
  \tilde b\tilde a=\tilde w\,z(w_2,w_1).
\]
Thus the paper's central element $z(w_2,w_1)$ corresponds to $z^{-1}$.
In the right-equivariant model the paper's left translation sends $F$ to
$g\mapsto F(g\tilde w)$. For lifts carrying their parabolics,
`Product.apply_rep` evaluates `Product.join_left` at $F$ and $g$ to obtain
\[
  F(g\tilde w)=\sigma(z^{-1}) F(g\tilde b\tilde a).
\]
The inverse comes from right equivariance under the source zero Levi.
Write $x$ for `C.x` and $\chi$ for `C.character`. The hypotheses $z^{-1}=e(x)$
and $\sigma(e(y))v=\chi(y)v$ give exactly the multiplier $c=\chi(x)$.
This uses no order-two assumption on the correction.

## The two target models

`Product.sameAction_of_scalar` assumes only that $\sigma(z^{-1})v=cv$
for every vector. Given $m$ in the target zero Levi, write $m_w$ for
`w.levi m` and $m_{ab}$ for `a.levi (b.levi m)`. Applying $\sigma$ to
`Product.levi_eq` gives
\[
  \sigma(m_w)\sigma(z^{-1})=\sigma(z^{-1})\sigma(m_{ab}).
\]
Evaluating at $v$ and using linearity gives
$c\,\sigma(m_w)v=c\,\sigma(m_{ab})v$. Applying $\sigma(z)$ cancels the
scalar because $\sigma(z)(cu)=\sigma(z)\sigma(z^{-1})u=u$. This proves
`SameAction a b w σ`. Together with `Product.split_eq` for the exponents,
it permits `Product.cast` to identify the targets by the identity on
underlying sections.

## Comparing the operators

`Product.leftCocycle_of_scalar` uses this witness of `SameAction` and
compares the two intertwining maps on each smooth section $F$ at each $g$.
By `WeylLift.normalizedLeft_apply` and `Product.cast_apply`, the direct
operator and the cast composite have values
\[
  \kappa c\,F(g\tilde b\tilde a) \qquad\text{and}\qquad
  \kappa_2\kappa_1 F(g\tilde b\tilde a),
\]
respectively. They agree when $\kappa_1\kappa_2=\kappa c$.

Finally `archimedeanLeftCocycle` takes $c=\chi(x)$ and uses `A.first`,
`A.second` and `A.direct` for $\kappa_1$, $\kappa_2$ and $\kappa$. Under
`Compatible A C`, [`liftScalar`](LiftScalarProof.md) gives
$\kappa_1\kappa_2=\kappa\chi(x)$ in $\mathbb C^\times$.
Passing to complex scalars supplies the required
identity. The realization of these factors and of the character action for
particular classical groups remains an input. The argument concerns the
translation factor of the normalized intertwiner.
