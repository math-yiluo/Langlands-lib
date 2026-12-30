# Ambient descent after a paired geometric change of torus

`Langlands.Endoscopy.Weighted.Facet.facetRechart` proves `FacetRechartStatement` from [FacetRechart](FacetRechart.md). The statement formalizes the change of descent coordinates for the embeddings discussed there. The proof uses the common word presentations of the larger charts to control the action on roots outside the transporter subgroup.

The [rank-one comparison](FacetRechartLift.md) expresses a subgroup reflection lift in the larger chart. The [rules for paired actions](FacetRechartAction.md) track the resulting multipliers through products, inverses and restriction. The [word calculation](FacetRechartWords.md) uses the Waldspurger prime and rank bounds to obtain invertibility of the Weyl group orders and compares the signs in the two fields. These three steps give the common correction data used below.

Write $g$ for the image of one transporter in its ambient group. For a tame operator $\tau$ choose a realizer $\sigma$ in each field. The correction in this field is $n_\tau=g^{-1}\sigma(g)$. Any two realizers differ on the right by an element fixing the tame field, which fixes $g$. Thus the same $n_\tau$ works for every realizer.

`Rechart.paired_coboundary` gives the two corrections a common character action $w_\tau$ in the Weyl group of the subsystem, and hence a common permutation $e_\tau$ of the full ambient root set. `Paired.lines` chooses a common degree $d_\tau(b)$ and unit residue $u_\tau(b)$ for the correction on each input line $b$. The geometric scalars representing this leading term may differ between the fields.

Let $t$ be the original transport. `corrected` defines the new transport $s$ by

$$
\begin{aligned}
s_{\rm wt}(\tau)&=w_\tau t_{\rm wt}(\tau), &
s_{\rm ind}(\tau,a)&=e_\tau(b),\\
s_{\rm shift}(\tau,a)&=t_{\rm shift}(\tau,a)+d_\tau(b), &
s_{\rm res}(\tau,a)&=t_{\rm res}(\tau,a)u_\tau(b),
\end{aligned}
\qquad b=t_{\rm ind}(\tau,a).
$$

The image index $b$ occurs because the old Galois action acts first. In `Rechart.realizes`, substituting $\sigma(g)=g n_\tau$ in the conjugation formula gives the torus action. Naturality of the adjoint action gives the tangent formula and the action on the new root vectors $\operatorname{Ad}(g)X_a$. On the line indexed by $a$, `LiftGrade.reduce_mul` identifies the leading term of the product of the old multiplier and the correction at $b$. Elements fixing the tame field fix both $g$ and the original root vectors, so the new root vectors also satisfy the tame clause.

`Rechart.joint` applies this calculation to both fields with the same correction data. Cancelling the original character action on the right leaves $w_\tau$, proving the required Weyl group membership.
