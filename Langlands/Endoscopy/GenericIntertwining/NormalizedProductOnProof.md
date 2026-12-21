# Multiplicativity of normalized Weyl operators for a single triple

`Langlands.Endoscopy.GenericIntertwining.normalizedProductOn` proves
[`NormalizedProductOnStatement.{u, v}`](NormalizedProductOnStatement.md).
It gives the operator calculation at one parameter in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §A.6, pp. 151–152,
proof of Proposition 1.7.2. The same-Levi identities are needed only for
one triple and one pair of transports. The left translation identity of
Lemma A.6.1 is a hypothesis.

## Proof

Write \(Q=\tilde a^{-1}E\tilde a\), \(S=\tilde w^{-1}F\tilde w\) and
\(T=\tilde b^{-1}F\tilde b\) for `a.pullback`, `w.pullback` and `b.pullback`.
The two translations by \(\tilde a\) carry sections from \(Q\) to \(E\) and
from \(S\) to \(T\), respectively. For either transport `t`, the local
lemma `hleft` gives `t.left π κ₁ x = κ₁ • t.left π 1 x` by unfolding
`Lift.Transports.left` and applying `one_smul`.

Unfolding `Lift.normalizedOperator` and `Lift.Transports.normalized` gives
\(N(w)=\kappa L(\tilde w)\circ R_{S\mid D}\). The proof uses `hmult` in
reverse to factor \(R_{S\mid D}\) through \(Q\), then applies the cocycle
`hcoc`. This expresses \(N(w)\) as
\[
 C\circ \kappa_2 L(\tilde b)\circ \kappa_1 L(\tilde a)
  \circ R_{S\mid Q}\circ R_{Q\mid D},
 \qquad C=\texttt{F.map (p.cast π)}.
\]
Here \(C\) identifies the targets induced from \(b(a\pi)\) and \(w\pi\).

`DFunLike.ext` reduces the equality to a section \(f\). Put
\(x=R_{Q\mid D}f\). Applying `DFunLike.congr_fun` to `hconj` at \(x\)
and expanding compositions with `IntertwiningMap.comp_apply` gives
\[
 L(\tilde a) R_{S\mid Q}x=R'_{T\mid E} L(\tilde a)x.
\]
The proof extracts \(\kappa_1\) with `hleft` on \(S\), substitutes this
identity, and moves the scalar inside \(R'_{T\mid E}\) by `map_smul`.
Using `hleft` in reverse on \(Q\) yields
\[
 C\bigl(\kappa_2 L(\tilde b) R'_{T\mid E}
   (\kappa_1 L(\tilde a) R_{Q\mid D} f)\bigr)
 = C\bigl(N(b)(N(a)f)\bigr),
\]
where \(N(b)\) acts on sections induced from \(a\pi\). No step requires a
nonzero scalar.
