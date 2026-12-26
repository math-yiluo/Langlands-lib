# Assembly of an unramified diagram with identity final conjugator

The theorem `diagramUnramifiedStatement` proves
[`DiagramUnramifiedStatement`](DiagramUnramified.md) by constructing a
`DiagramUnramified` structure. The diagram is the one in
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*
(`waldspurger-2009-twisted-weighted-fl`), §5.4, pp. 151–152, which cites
Lemma 5.7(ii) of *L'endoscopie tordue n'est pas si tordue* (§5.9(ii),
pp. 69–70, of the 15 May 2006 manuscript). The statement page gives the
conventions.

The lemma `diagramUnramified_of_components` uses four hypotheses in sequence.

* [`DiagramUnramifiedToriStatement`](DiagramUnramifiedTori.md) gives
  the integral pair $P$. It contains the tori $B$ and $S$, the conjugators $h,g_0$, the
  isomorphism $c$ from the base change of $S$ to that of the reference torus
  $T$, the automorphism $\beta$ of $S$ and the quotient $\pi:S\to B$.
* [`DiagramTorsionCoordinateStatement`](DiagramTorsionCoordinate.md)
  gives the torsion coordinate $A$ of $P$.
* [`DiagramTwistedPointStatement`](DiagramTwistedPoint.md) gives the
  twisted point $Q$ of $A$.
* [`DiagramFixedSubtorusStatement`](DiagramFixedSubtorus.md) gives the
  fixed subtorus $W$ of $S$ inside the centralizer of the twisted point.

The proof also constructs the field `intertwine` and the regular direction
that the last statement needs.

## The Galois condition on $\epsilon$

The tori statement asks that $\sigma(\epsilon)\epsilon^{-1}$ lie in the
centre of $H(\bar F)$ for every $\sigma$. The endoscopic rationality
hypothesis gives $\sigma(\epsilon)=u(\xi(z_\sigma))\,\epsilon$, so
$\sigma(\epsilon)\epsilon^{-1}=u(\xi(z_\sigma))$
(`mul_inv_cancel_right`). This element is central by the field `centerH` of
the central cocycle $Z$.

## Conjugation commutes with the base change of $\theta$ (`intertwine`)

Write $\mathbb B$ for base change from $F$ to $\bar F$ and
$g\in G(\bar F)$ for the image of $g_0$ under $p\,i\,\iota:C\to G$.

1. **$g$ is $\theta$-fixed** (`conjugator_fixed`). The image of $g$ under
   $\theta$ is the image of $g_0$ under $p\,i\,\iota\,\theta$. The
   neutral-component clause of the reference diagram
   (`IsConnectedFixed.comp_eq`) gives $\iota\,\theta=\iota$.
2. **Rational points of the base change** (`sectionOver_eq`). The section
   `GeometricLie.sectionOver K g` of the base change over $K$ equals the
   rational point `(baseChangeCoeffEquiv F K M).symm g`. The proof compares
   the underlying scheme morphisms through `Lie.affineBaseChangeEquiv`.
   This generalizes the analogous result in `DiagramToralTransportProof`
   from fields in universe `0` to fields in any universe `u`.
3. **Naturality** (`sectionOver_map`). For $f:M\to N$, the section of
   $f(g)$ is the section of $g$ followed by $\mathbb B(f)$. This follows
   from item 2 and `baseChangeCoeffEquiv_map`.
4. **Commutation** (`innerIso_sectionOver_comm`). If $\theta(g)=g$, then
   $\operatorname{Int}(g)\circ\mathbb B(\theta)=
   \mathbb B(\theta)\circ\operatorname{Int}(g)$ on $\mathbb B(G)$. This is
   `innerIso_hom_comp` for $j=\mathbb B(\theta)$, rewritten with item 3 and
   $\theta(g)=g$.

`intertwine` asserts $\mathbb B(\beta)\circ c=c\circ\mathbb B(\alpha)$ as
maps from $\mathbb B(S)$ to $\mathbb B(T)$. The field `conjG` of $P$ says
$c\circ\mathbb B(t)=\mathbb B(s)\circ\operatorname{Int}(g)$, where
$s:S\to G$ and $t:T\to G$ are the inclusions. The base change of the
closed immersion $t$ is a monomorphism (`IsClosedSubgroup.baseChange`,
`mono_overHom`), so it can be cancelled on the right
(`eq_of_comp_eq_of_mono`). After composing with $\mathbb B(t)$, the left side
becomes

$$
\mathbb B(\beta)\,\mathbb B(s)\,\operatorname{Int}(g)
=\mathbb B(s)\,\mathbb B(\theta)\,\operatorname{Int}(g)
=\mathbb B(s)\,\operatorname{Int}(g)\,\mathbb B(\theta)
=c\,\mathbb B(t)\,\mathbb B(\theta)
=c\,\mathbb B(\alpha)\,\mathbb B(t),
$$

in diagrammatic order. The steps use `conjG`, the restriction field
`restrict` of $P$ ($\beta$ followed by $s$ equals $s$ followed by
$\theta$), item 4, `conjG` again, and the restriction field `restrict` of
the reference diagram ($t$ followed by $\theta$ equals $\alpha$ followed
by $t$).

## The regular direction on $S$ (`hasFixedRegularDirection`)

The fixed subtorus statement needs `HasFixedRegularDirection s β`. The
hypothesis gives an $\alpha$-fixed cocharacter $\nu$ of $\mathbb B(T)$
whose centralizer in $\mathbb B(G)$ is represented by $\mathbb B(t)$.
Take $\nu'=\nu\,c^{-1}$, a cocharacter of $\mathbb B(S)$.

* **$\nu'$ is $\beta$-fixed.** Inverting `intertwine` gives
  $c^{-1}\,\mathbb B(\beta)=\mathbb B(\alpha)\,c^{-1}$, so
  $\nu\,c^{-1}\,\mathbb B(\beta)=\nu\,\mathbb B(\alpha)\,c^{-1}=\nu\,c^{-1}$.
* **The centralizer of $\nu'$ is represented by $\mathbb B(s)$.**
  Inverting `conjG` gives
  $\mathbb B(t)\,\operatorname{Int}(g)^{-1}=c^{-1}\,\mathbb B(s)$.
  `SubgroupFunctor.IsRepresentedBy.torusCentralizer_of_iso_square`, applied
  with the identity of the source $\mathbb G_m$ of the cocharacters and the
  inner automorphism $\operatorname{Int}(g)^{-1}$ of $\mathbb B(G)$,
  carries the representative $\mathbb B(t)$ of the centralizer of
  $\nu\,\mathbb B(t)$ to the representative
  $\mathbb B(t)\,\operatorname{Int}(g)^{-1}=c^{-1}\,\mathbb B(s)$ of the
  centralizer of $\nu\,c^{-1}\,\mathbb B(s)$. The lemma
  `isRepresentedBy_of_iso_comp` removes the isomorphism $c^{-1}$.
  A representative may be precomposed with an isomorphism by
  `SubgroupFunctor.range_iso_comp` and the stability of monomorphisms under
  composition.

## The assembly

Once the tori statement gives $P$, the coordinate statement applied to
$Z$, the rationality hypothesis and $P$ gives $A$. Applying the twisted
point statement to the group bound, the origin $O$ and $A$ gives $Q$.

For the fixed subtorus statement, the proof uses the bound on $G$ and
the reference reductive model. The fields `m`, `pos`, `tame` and `power`
of `Q.twist` supply the torsion condition on its automorphism $\alpha$.
The point $Q$ also supplies the integral, model, neutral-component and
intersection data. The pair $P$ supplies the maximal torus $S$, its
inclusion $s$, its model and the automorphism $\beta$. The field `Q.restrict`
and the regular direction above complete the hypotheses for constructing
$W$. The resulting diagram is
$\langle P,\ \texttt{intertwine}\ P,\ A,\ Q,\ W\rangle$.

Finally, `diagramUnramifiedStatement` applies `diagramUnramified_of_components`
to [`diagramUnramifiedTori`](DiagramUnramifiedToriProof.md),
[`diagramTorsionCoordinate`](DiagramTorsionCoordinateProof.md),
[`diagramTwistedPoint`](DiagramTwistedPointProof.md) and
[`diagramFixedSubtorus`](DiagramFixedSubtorusProof.md).
