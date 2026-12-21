# Central translation on the prescribed torus

Arthur, *A stable trace formula I*, §4, pp. 58 and 64–65, uses inverse
central equivariance on tests. The target character on the inverse image
of the prescribed torus is $\widetilde\zeta'=\widetilde\lambda'\cdot
(\zeta\circ p)$, using the chosen extension of the kernel character.
The convention for translation here is $f^z(x)=f(zx)$, as in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, IV.2.1 (2), p. 443.

On a fixed central character space, translation acts by the inverse
character value. `LocalTestData.eval_translate` and
`InfiniteData.eval_translate` verify this description at the level of
function values, including joint smooth tests at infinity.
For finite sets `CompatibleAt` compares local central elements by
inserting them separately into the adelic tori and applying the actual
projection. `characterAt` multiplies the single-place character identity
to obtain the formula on these finite products. On adelic points we use
the defining character identity directly.

For $u$ upstairs and $z=p(u)$, the correction in the matching formula is
\[
  f\longmapsto f^z,\qquad
  g\longmapsto \widetilde\lambda'(u)g^u.
\]
Indeed both sides are multiplied by $\zeta(z)^{-1}$. Linear transfer on
orbital classes and the graph criteria give `centralAt` and `central`
under `TransferData.Hypotheses`. Precomposition of a stable functional
with transfer gives `pullbackAt` and `pullback`. The two transpose lemmas
evaluate these functionals on translates, retaining the same correction
on the target side. This calculation covers the prescribed central tori.
Translations outside them require additional local transfer information.
