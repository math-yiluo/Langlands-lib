# Invariant measure from ordered products on quotients

This is an internal consequence of `PowerAdaptedSection.quotientProduct` and
`measurePreserving_of_central_orbit`. The measure `quotientMeasure` is the
pushforward of a finite product of nonzero finite invariant block measures.
It is finite, and nonzero if the product map is measurable. Exact translation
equivariance for a tuple implies invariance under its image by preservation of
the product measure.

For the more general translation argument, let $M$ project by $\varphi$ into
$\prod_i H_i$ with kernel contained in a finite central image $\iota(A)$.
Each $G_i$ maps to $M$ and projects surjectively onto the $i$th coordinate,
with trivial other coordinates. Assume the block subgroups $\Gamma_i$ map to
the left subgroup $\Lambda$ of $M$.

Lift the coordinates of $\varphi(m)$ to $u_i$ in the blocks. For chosen
representatives $v_i$ before translation and $w_i$ afterwards, the discrepancy
$\delta_i=w_i(v_i u_i)^{-1}$ belongs to $\Gamma_i$. Write $b$ for ordered
multiplication in $M$. The products $b(\delta)b(v)m$ and $b(w)$ have the
same projection by `projected_blockOrderedProduct`. Thus they differ on the
right by $\iota(a)$ for some $a$. The factor $b(\delta)$ vanishes on passing
to the left quotient. This proves `quotientProduct_translate_mod_center`.

If the pushforward is invariant under $\iota(A)$, the finite averaging lemma
now proves `quotientMeasure_invariant` for every measurable right translation.
The argument uses exact commutation only for the central coefficients.
