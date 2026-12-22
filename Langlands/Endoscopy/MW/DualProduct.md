# The connected centralizer product

`Langlands.Endoscopy.MW.DualProductStatement` is the matrix construction
in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.2–3, pp. 58–60. It treats the dual subgroup and the twisted
element of the new datum.

Use a common matrix realization of two twisted L-groups with the same
Weil group \(W\) and representative of the twist. `DualSubgroup` records
the smaller L-group as a subgroup of the larger, including connectedness
of its kernel and stability under the twist and its inverse. Write
\(\widehat M\subset\widehat G\) for the kernels. Assume that the smaller
model is reductive in the sense of `MatrixLGroup.IsReductiveModel` and
that a positive power of the twist representative belongs to
\(\widehat M\). This last condition includes a representative of finite
order. No parabolicity hypothesis is needed for this part of the
construction.

Given a continuous ambient central cocycle \(a\) and a smaller datum
\((\mathcal M',\widetilde\zeta)\) with class represented by \(a\), one can
choose \(z\in Z(\widehat M)\) such that for every
\(v\in Z(\widehat M)^W\), the element
\(\widetilde s=vz\widetilde\zeta\) and the set product
\[
  \mathcal G'(\widetilde s)
   = Z_{\widehat G}(\widetilde s)^\circ\,\mathcal M'
\]
give an `EndoscopicDatum` of the larger group with cocycle exactly \(a\).
Here `fixedCenter` uses conjugation by the matrix coordinates of the
smaller L-group. The new datum contains the old subgroup and dual group,
and \(\widehat M'=(\widehat M\cap\widehat G'(\widetilde s))^\circ\).
Removing the twist on the right gives `TwistedTransferFactor.IsDatumImage`
in Kottwitz–Shelstad coordinates.

This assertion concerns the product and the identity component of the
intersection. Identifying the full intersection as a Levi and realizing
the quasi-split group over the local field require additional geometry.
