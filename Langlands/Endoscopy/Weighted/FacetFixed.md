# Upper endpoints and small moves in a fixed apartment

`FixedGeometryStatement` combines the two moves used in the induction on
depth. It is derived from Waldspurger, *Endoscopie et changement de
caractéristique*, §2.4, Lemmas 2.4.1–2, and §2.10, proof of Lemma 2.10.2
(`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
It uses the split cuts of [FacetVertex](FacetVertex.md) and the affine
action on roots of [FacetChart](FacetChart.md).

* `t.Admissible v d` requires a position satisfying the fixed point
  equations on the chosen roots, with all character values and the depth
  integral at the residue characteristic. `t.Grid e` requires that the
  shifts belong to $(1/e)\mathbb Z$ and that the weight image be a finite
  group. These are conditions on the transport data.
* `FixedEndpointStatement` asks for a positive denominator uniform over
  all such actions, fields and admissible starting points for given
  absolute data, root subset and positive splitting denominator. It
  assumes `WaldspurgerGood`, the rank bound and a splitting denominator
  prime to the residue characteristic. The endpoint in `t.Upper` is
  admissible, lies in the closed cell and maximizes depth even over the
  split closed cell. Admissible points in the starting cell attain depths
  above every strict lower bound on that maximum. This includes an open
  upper end. The uniform denominator only concerns the depth.
* `NearbyStepStatement` uses an integral cocharacter whose values on the
  chosen roots are invariant. For every positive rational bound there
  must be a smaller positive prime-integral parameter $\delta$ for which
  $(v+\delta\mu,d+2\delta)$ is admissible and the starting point lies in
  the closure of its cell. This direction of incidence is essential to
  the singleton test at the higher depth.

The reason to take the maximum before descent is that at a fixed position
the root cut at a permuted root differs from the original cut by precisely
the shift. Translation by a grid value preserves closed incidence, as
`CutClosure.translate` proves. Thus the split closed cell is stable under
the affine action on root values, allowing averaging of a displacement
from a fixed point. For the second move `rootDepth_step` computes the
change in the root cut as $\delta(2-\langle\alpha,\mu\rangle)$.
`Transport.Admissible.step` proves preservation of the fixed point
equations and the denominator conditions for every prime-integral step.
