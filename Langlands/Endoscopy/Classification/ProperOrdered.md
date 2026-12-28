# Ordered transfer from a joint span of residual matches

This reduction concerns (ECR2) in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6 for packets obtained by induction as in §1.10. It uses the ordered factors from the fixed table of transfers, including in equal degree. The marked packet on the ambient group may differ from its table packet.

Fix keys $x,y$, representatives $s,t$ respectively and the ordered data $H,E$ they determine. For a pure test $h$ of $H$, write $[h]$ for its tensor after transport to the two packet keys. In the product of the test space at $y$ and the ordered product test space at $x$, `orderedSpan` is the complex span of

$$
   (g,[h]) \quad\text{with}\quad g\text{ supported at }t,\quad
   g\leftrightarrow_E k,\qquad H(h)=E(k).
$$

Here $k$ is one pure test and the last equality compares the two products of factor characters. It can be furnished directly by `single`, or by `linked` from `Factors.Linked` using the principal matches and character identities in that construction. The generator needs no ambient match. There is no independence requirement on either projection of the span.

Assume (ECR2) for the table packet at $y$ and $t$. The tensor of the two upper factor distributions on the second coordinate minus the signed occurrence sum on the first is a linear form. On each generator the equality of factor products followed by lower (ECR2) gives zero. Its kernel therefore contains the whole span. `value` evaluates a single upper pair and `sum` evaluates a finite sum of upper pairs, including the empty sum, provided the indicated joint vector belongs to the span. These statements use only lower **single** matches.

For `ProperModel.ordered`, take a positive presentation of $x$ with residual key $y$, an `OriginChart`, a common marked packet $Q$, the indicated topology hypotheses, and the ordinary induction trace statement. Suppose $s$ and the extension by zero of $t$ agree in the full component quotient. For each supported match $f\leftrightarrow_H h$ require that $(C.\mathrm{fullResidual}(f),[h])$ belong to the span. Applying `value` and `ProperModel.padded` gives (ECR2) for $Q$ at $s$. The quotient equality is used only on the ambient distribution after the Arthur shift. All matches and factors still use the given representatives.

When $s$ is exactly the extension by zero, `ordered_linked` obtains the span hypothesis from a linked residual match for each supported upper match. Support of the contracted test follows from the chart. The linked data may depend on the match. Existence of such data, or the more general span condition, remains a hypothesis.
