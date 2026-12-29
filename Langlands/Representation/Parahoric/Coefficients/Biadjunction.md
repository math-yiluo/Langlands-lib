# Induction as a left adjoint and its invertible unit

Fix profinite $G,L$ of invertible pro-order over $k$ and a normalized
pair `D : Parahoric.Pair ι`. Denote restriction and induction by $R,I$.
Under `h : D.IsProduct` the adjunction `leftAdj D hG hL h` gives
$I\dashv R$ on smooth representations. Its unit is exactly the inverse of
the right counit $\epsilon:RI\to\mathrm{id}$ by `leftAdj_unit` and
`resIndIso_hom`. In particular `leftAdj_unit_isIso` concerns the actual
unit natural transformation.

The construction first proves that $R$ detects equality of maps out of
$IM$ (`res_ext`), even before imposing the product condition. Every
$G$-map $a$ has an inner inverse $b$ satisfying $aba=a$ by splitting the
surjection onto its image and extending the resulting section. For maps
$f,g:IM\to N$ with $Rf=Rg$, apply this to $a=f-g$. The right adjunction
implies $bf=bg$ by comparing their transposes. Thus $ba=0$ and $a=0$.

For the product case let $\eta:\mathrm{id}\to IR$ be the right unit.
The right triangle identity gives $R\eta_N=\epsilon_{RN}^{-1}$. An
inner inverse $s_N$ of $\eta_N$ therefore restricts to $\epsilon_{RN}$.
This characterizes $s_N$ uniquely by `res_ext`, which also gives its
naturality (`leftCounit`, `res_leftCounit`). The two triangle identities
for $\epsilon^{-1}$ and $s$ follow by cancellation, using `res_ext` on
induced objects. The same argument gives $\eta_N s_N=1_{IRN}$
(`counit_unit`).

This adapts `Langlands.Representation.Parahoric.Biadjunction` via the
field-valued right adjunction, smooth complete reducibility and the
product isomorphism. Compare Dat, arXiv:math/0607405v1, Corollaire
2.9(i–ii), §2, pp. 7–8, and Crisp–Meir–Onn, arXiv:1607.04486v1, Theorems
2.15(2–3), pp. 9–10, and 2.20(2), p. 12. The proof uses no basis of
normal subgroups compatible with the product.
