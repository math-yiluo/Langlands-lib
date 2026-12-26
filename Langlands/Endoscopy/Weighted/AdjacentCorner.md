# Adjacent normalizer ratios and the corner sign

In the exceptional cases of the reflection calculation for Mœglin–Waldspurger I.6.3 (13), the ambient matrix is the longest lift in each rank-two block. The second word, transported to that block, comes from one of two rank-one embeddings. `Matrices` records compatibility of a product of rank-two homomorphisms with the two simple coroot maps. Its `diagonal` lemma gives the same compatibility for the highest coroot by multiplying these simple coroots.

Write $n$ for the first word, $m$ for the second and $g$ for the transporting element. The normalizer ratio is $n(gm(hg)^{-1})^{-1}$, where $hg$ in parentheses means the action of $h$ on $g$. The theorems assume this ratio represents the given torus element via an injective homomorphism.

* `Matrices.positive` uses `folded_reflection` on the rescaled symmetric-square lift. The ratio is the highest coroot at $2/(c_1 c_2)$.
* `Matrices.negative` uses the rescaled rank-one lift on the outer two coordinates. `corner_lift` compares it at unit scale with the longest lift. Cancellation gives the highest coroot at $c^{-1}$ times the second simple coroot at $-1$.

`CornerValue` describes the latter form with a general scalar map $δ$ and distinguished auxiliary coordinate $k$, the residual second-coroot argument being $δ(k)$. At a single inversion acting trivially on scalars, `corrected_corner` proves this form for the corrected cochain if the original ratio has the prescribed torus form, the point has root value $k$, and the correcting coroot factors through the highest coroot by $δ$. The correction changes only the highest-coroot parameter. The auxiliary coordinate follows from inversion of the distinguished root value.
