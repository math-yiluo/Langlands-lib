# Extension of a comparison across exchanged supports

This is an internal construction for the two support spaces in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Appendix B, Proposition B.3.2(2b), pp. 159–160 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). In the function model, the two spaces consist of functions supported on the identity component and on its complement. Right translation by an outside involution exchanges them. The construction here works equally well when the two actions of the involution come from different realizations, for instance from the signed action on terminal cokernels and right translation on the opposite induction. Its hypotheses are purely algebraic.

Let $H$ have index two in $G$, and choose $e$ of order two outside $H$. For a representation $\rho$, a `Support` consists of an $H$-equivariant projection $p$ satisfying
\[
p+\rho(e)p\rho(e)=1.
\]
Then $p\rho(e)p=0$ by applying the displayed identity to $px$ and cancelling $\rho(e)$. For a second such representation $(\sigma,q)$, a `SupportMap` is an $H$-map $a$ with $ap=a=qa$. It records a map from the first support to the first support, extended by zero.

`SupportMap.extend` is the full-group map
\[
 a+\sigma(e)a\rho(e).
\]
Conjugation by $e$ preserves $H$, so the second summand still intertwines $H$. The sum intertwines $e$ since $e^2=1$. The two cosets now give equivariance on all of $G$. The first support recovers $a$ (`extend_first`), and `extend_second` computes the forced value on the other support. The decomposition of a vector by the two projections proves uniqueness and the reduction of commutativity with a full-group map to the first support (`extend_square`). If $ba=p$ and $ab=q$, the same uniqueness gives inverse maps on the whole spaces. `SupportMap.equiv` packages the resulting representation equivalence.

For the nontrivial quotient character $\chi$, `Support.twistEquiv` identifies $\rho$ with $\chi\rho$ by taking $a=b=p$. The resulting map is $p-\rho(e)p\rho(e)$, with opposite signs on the two supports. This argument requires exchanged projections. No claim about self-twists of arbitrary extensions is made.
