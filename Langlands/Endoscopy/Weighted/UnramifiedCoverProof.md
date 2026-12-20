# Pinned groups and derived covers over a finite quotient: proof

`Langlands.Endoscopy.Weighted.unramifiedCover` proves
[`UnramifiedCoverStatement`](UnramifiedCover.md) for every characteristic-zero
nonarchimedean local field $k$ and finite group $\Gamma$. Every part of the
statement follows from the definitions. The only mathematical input is that the
quotient map $\pi\colon \operatorname{Gal}(k^{\mathrm{sep}}/k)\to\Gamma$ of an
`UnramifiedQuotient` is surjective. Neither the open kernel nor the inertia
condition of the quotient is used, and neither is the hypothesis of
characteristic zero.

## Two lemmas on based actions

`pinnedFixedCentre_comp_surjective` states that for a based action
$s\colon\Gamma\to$ `basedAutomorphisms D.datum D.base` and a surjective
homomorphism $p\colon G\to\Gamma$, the actions $s\circ p$ and $s$ have the same
`pinnedFixedCentre`. Both subgroups consist of the points $\kappa$ of
`dualCentre D` fixed under the dual action. A point fixed by every $s(\gamma)$
is fixed by every $s(p(\sigma))$. Conversely, write $\gamma=p(\sigma)$ by
surjectivity.

`indexEquiv_image_simple` states that the index bijection of a based
automorphism $a$ maps `D.simple` onto itself. The defining property of
`basedAutomorphisms` says that $i$ lies in the support of the base exactly
when $a(i)$ does. The forward inclusion is this property read from left to
right. For the reverse inclusion, a simple index $i$ is the image of
$a^{-1}(i)$, which is simple by the property applied to $a^{-1}(i)$.

## The theorem

Given $\pi$, a based datum $M$, an action $\mu$ of $\Gamma$ and
$m$ : `UnramifiedPinning π M μ`, the proof eliminates $m$ by `cases`. Its only
constructor `ofPin` replaces $M$ by `pinningDatum d.pin` for a
`DiagramPinned` $d$ and $\mu$ by an action $\rho$. It also supplies the
equation `star` : $\rho\circ\pi = $ `pinningStar d.pin`.

- **Fixed centre.** By construction `m.fixed` is
  `pinnedFixedCentre d.datum (pinningStar d.pin)`. Rewriting with `star`
  turns it into the fixed centre of $\rho\circ\pi$, and
  `pinnedFixedCentre_comp_surjective` applied to the surjection $\pi$ gives
  the fixed centre of $\rho$.
- **Simple roots.** For each $\gamma$, `indexEquiv_image_simple` applies to
  $\rho(\gamma)$. This part uses only that $\rho(\gamma)$ is a based
  automorphism.
- **Covers.** For a second datum $A$ with action $\alpha$, the pinning $a$ is
  eliminated in the same way. This gives a `DiagramPinned` $c$, an action
  $\alpha$ and `star'` : $\alpha\circ\pi = $ `pinningStar c.pin`. The
  hypothesis `a.IsCover m f e j` is then by definition
  `IsDiagramLieCover c.pin d.pin f e j`. Its field `coroots` is the coroot
  equation of the statement. For the second equation, choose $\sigma$ with
  $\pi(\sigma)=\gamma$. The field `star` of the cover at $\sigma$ relates
  the coweight actions of `pinningStar c.pin σ` and `pinningStar d.pin σ`.
  Rewriting with `star` and `star'` replaces these two automorphisms by
  $\alpha(\gamma)$ and $\rho(\gamma)$, which gives the stated intertwining.

Lean's kernel check of the theorem uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
