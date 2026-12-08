# Uniqueness of the local spherical vector at a tame place

Fix a place \(v\) in the tame set of the Kazhdan–Patterson cover of
\(\mathrm{GL}_r\) over a number field, and write \(\widetilde G_v\) for the
local central extension, \(\widetilde H_v\) for the preimage of the diagonal
torus (`kpLocalTorusPreimage`), \(\widetilde U_v\) for the canonically lifted
upper unipotent group (`kpLocalLiftedUnipotent`) and \(\widetilde K_v\) for the
lifted integral level (`liftedLevel`).

`exists_inl_of_mem_kpLocalTorusPreimage` records that two elements of
\(\widetilde H_v\) commute up to a coefficient: since the torus is
commutative, the commutator \(my(ym)^{-1}\) projects to \(1\), so it is the
image of an element of the coefficient group.

## The theorem

`eq_kpLocalSphericalVector` assumes:

- \(H \le \widetilde H_v\) is a subgroup containing \(\widetilde K_v \cap
  \widetilde H_v\);
- every element of \(\widetilde H_v\) that commutes with all of
  \(\widetilde K_v \cap \widetilde H_v\) is a product \(hk\) with \(h \in H\)
  and \(k \in \widetilde K_v \cap \widetilde H_v\);
- \(\chi\) is a character of \(H\) that is \(1\) on \(H \cap \widetilde K_v\);
- \(\varepsilon\) is an injective character of the coefficient group.

It concludes that a function \(\varphi : \widetilde G_v \to \mathbb C\) with

- \(\varphi(gk) = \varphi(g)\) for \(k \in \widetilde K_v\),
- \(\varphi(1) = 1\),
- \(\varphi(mg) = \chi(m)\varphi(g)\) for \(m \in H\),
- \(\varphi(ug) = \varphi(g)\) for \(u \in \widetilde U_v\),
- \(\varphi(\zeta g) = \varepsilon(\zeta)\varphi(g)\) for a coefficient
  \(\zeta\) (genuineness)

equals `kpLocalSphericalVector` of \(\chi\): the function with value
\(\chi(m)\) at \(muk\) (\(m \in H\), \(u \in \widetilde U_v\),
\(k \in \widetilde K_v\)) and \(0\) off such products.

This is the standard argument that the \(\widetilde K_v\)-fixed vectors of a
genuine unramified principal series of a metaplectic cover, induced from a
maximal abelian subgroup of the torus preimage, form a line spanned by the
normalized spherical vector that Kazhdan and Patterson use in *Metaplectic
forms*, §II.1. The maximal abelian subgroup enters here through the
centralizer hypothesis on \(H\).

## Proof

On a product \(g = muk\) the laws give \(\varphi(muk) = \varphi(mu) =
\chi(m)\varphi(u) = \chi(m)\varphi(1) = \chi(m)\), which is the value of
`kpLocalSphericalVector_apply`.

Otherwise the spherical vector vanishes (`kpLocalSphericalVector_eq_zero`),
and it remains to show \(\varphi(g) = 0\). The local Iwasawa decomposition
`exists_kpLocalTorus_mul_unipotent_mul_liftedLevel` writes
\(g = muk\) with \(m \in \widetilde H_v\), \(u \in \widetilde U_v\),
\(k \in \widetilde K_v\). Since \(m\) normalizes \(\widetilde U_v\)
(`conj_mem_kpLocalLiftedUnipotent`),
\(\varphi(muk) = \varphi((mum^{-1})m) = \varphi(m)\).

- If \(m\) commutes with all of \(\widetilde K_v \cap \widetilde H_v\), the
  centralizer hypothesis writes \(m = hk'\) with \(h \in H\) and
  \(k' \in \widetilde K_v \cap \widetilde H_v\). Then
  \(g = h\,(k'uk'^{-1})\,(k'k)\) is a product of the excluded form, a
  contradiction.
- Otherwise some \(y \in \widetilde K_v \cap \widetilde H_v\) does not commute
  with \(m\), and \(my = \zeta\,ym\) for a coefficient \(\zeta \ne 1\). As
  \(y \in H \cap \widetilde K_v\),
  \[
  \varphi(m) = \varphi(my) = \varepsilon(\zeta)\varphi(ym)
  = \varepsilon(\zeta)\chi(y)\varphi(m) = \varepsilon(\zeta)\varphi(m),
  \]
  and \(\varepsilon(\zeta) \ne 1\) by injectivity, so \(\varphi(m) = 0\).
