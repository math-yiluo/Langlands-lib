# Proof of the connected centralizer product construction

`Langlands.Endoscopy.MW.dualProductStatement` proves `DualProductStatement`.
It implements the dual construction of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.2–3, pp. 58–60.

## Central translation

Write \(x=(m,w)\in\mathcal M'\). The cohomology condition for the smaller
datum supplies \(b\in Z(\widehat M)\) such that its cocycle is
\(a(w)bmb^{-1}m^{-1}\). Replacing \(\widetilde\zeta\) by
\(\widetilde s=vb^{-1}\widetilde\zeta\), where \(v\) commutes with the
matrix coordinates of the smaller L-group, gives
\(\widetilde s m\widetilde s^{-1}=a(w)m\).
This proves the normalization with \(z=b^{-1}\).

The proof of `DualProduct.translate_semisimple` handles all central
translates \(t\widetilde\zeta\). Take \(n>0\) with the \(n\)-th power of
the twist in \(\widehat M\). Conjugation by \(\widetilde\zeta\) preserves
the center. Induction on powers gives
\(\widetilde\zeta^n\in\widehat M\) and
\((t\widetilde\zeta)^n\widetilde\zeta^{-n}\in Z(\widehat M)\).
The latter matrix commutes with its conjugate transpose because the dual
group is stable under conjugate transpose. For a normal matrix the
polynomial with simple roots exactly its spectrum annihilates it by the
continuous functional calculus. Thus the central ratio is semisimple,
as is its product with the commuting semisimple power
\(\widetilde\zeta^n\). Semisimplicity of a positive power implies that
of the original invertible operator in characteristic zero.

## The product subgroup

Let \(H=Z_{\widehat G}(\widetilde s)^\circ\). Conjugation by \(m\)
preserves the full centralizer in \(\widehat G\) by the normalized
equation and centrality of \(a(w)\). Continuity gives preservation of
\(H\). This proves closure of \(H\mathcal M'\) under products and
inverses. The normalized equation holds throughout this product.

On \(\widehat M\), commutation with \(\widetilde s\) and commutation
with \(\widetilde\zeta\) are equivalent. Taking identity components gives
\(\widehat M'\subset H\), so the kernel over \(W\) of the product is
exactly \(H\). The same calculation in the opposite direction gives
\((\widehat M\cap H)^\circ\subset\widehat M'\), and the reverse inclusion
follows from connectedness.

The closure of \(H\) inside \(\widehat G\) remains connected and
centralizes \(\widetilde s\), hence \(H\) is relatively closed. For a
continuous homomorphic section \(c\) of \(\mathcal M'\to W\), the
product subgroup is the preimage of \(H\) under the continuous map
\((g,w)\mapsto g c(w)_1^{-1}\) on the ambient L-group. This proves the
required relative closedness. The same \(c\) splits the product.

These facts give the new `EndoscopicDatum`. Finally
`DualProduct.datumImage` removes the twist from its matrix representative
and rewrites the conjugation and centralizer conditions in the coordinates
of `TwistedTransferFactor.IsDatumImage`.
