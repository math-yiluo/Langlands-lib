# Finite-level localization on the canonical adelic quotient

Let \(G\) be an affine, locally finite type group scheme over a number field
\(F\). Write \(\Gamma\) for its canonical rational subgroup. The adelic
splitting identifies \(G(\mathbb A_F)\) with
\(G(F_\infty)\times G(\mathbb A_{F,f})\). The image of \(\Gamma\) under this
splitting is `canonicalProductSubgroup`. The splitting and its inverse
induce `canonicalProductHomeomorph` on the two left quotients.

`canonicalProductMeasure` pushes the canonical quotient measure forward
along this homeomorphism. The homeomorphism carries right translation by an
adele to right translation by its pair of components, so the pushed-forward
measure is right invariant for connected reductive \(G\).
`canonicalProductL2` pulls back by the inverse homeomorphism and gives a
complex linear isometry on \(L^2\). The same translation identity proves
`canonicalProductL2_rightAction`. In particular, the archimedean action
becomes translation in the first factor.

`exists_canonicalFiniteLevelRealIntertwiner` assumes \(G\) is connected
reductive, its canonical quotient is compact, and \(\Gamma\) is discrete in
the adelic group. Given a nonzero bounded intertwiner for the archimedean
action on the canonical quotient, the theorem produces a discrete subgroup
\(\Delta\subseteq G(F_\infty)\) with compact left quotient, a finite
right-invariant Borel measure on that quotient, and a nonzero bounded
intertwiner into its \(L^2\) space. The proof composes the given map with
`canonicalProductL2` and applies `exists_finiteLevelRealIntertwiner` using
the compact open subgroup basis at the finite adelic identity. Discreteness
and compactness for the resulting real quotient follow from the
finite-level slice theorems.
