# Specialization of Laurent chamber traces

The scalar lemma `ShiftedLaurent.specialize` works with a family depending on
a torus parameter $t$ and displacement $y$. Assume that each chamber term is
a `FaceLaurent.Fraction` over an open set $O$. The sum after division by the
chamber theta factors is then a fraction $n/d$ of separated expressions with
$d(t,0)\ne 0$ on $O$. The theta reciprocals count as functions of $y$ alone.

Use `extend_limit` on the filter of regular displacements approaching zero.
This filter is nontrivial by density of the simultaneous theta domain. The
linear extension $L$ of the limit and evaluation at zero give two Laurent
polynomials $p(t)=L(n(t,\cdot))$ and $q(t)=d(t,0)$. At any $t\in O$ where
the weighted sum has limit $a$, multiplying by the continuous denominator
gives $a q(t)=p(t)$. If on a dense set intersected with $O$ the limit is a
continuous function $g(t)$, continuity extends $g q=p$ throughout $O$.
Thus every existing weight there is $g(t)$. The proof never needs to assert
existence of weights everywhere on $O$.

`term` is the single-chamber formula with the opposite operator composed
with the forward one, and with the denominator of this product taken at
the half displacement. `fraction` constructs its Laurent coordinates when
the two operators come from fractions evaluated at $t+\varphi(y)$, for a
continuous shift vanishing at zero. Invertibility at the center and continuity
there justify the two inversions by the matrix lemmas in `LaurentMatrices`
and the base inverse calculation in `FaceLaurentProof`.

`compare` cancels constant scaling factors by comparing the product at zero
and at half displacement, then the forward factor at zero and at full
displacement. `trace` transports the resulting operator through an equivalence,
retaining a scalar carried by the test operator. `continuous_pull` checks
continuity for the dual projection by embedding the compact target torus
in the product of its phase coordinates.
