# Proof of the geometric torus representatives for the three summands of the inverse

This module proves `DiagramUnramifiedSplittingStatement` from
`Langlands.Endoscopy.Weighted.DiagramUnramifiedSplitting` as the theorem
`diagramUnramifiedSplitting`. The statement concerns the chain defining $j_*$
and formula (1) in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.3, p. 151; its conventions are on the paired statement page. The proof below
is the one implemented in Lean.

## Setting

Let $K=F^{\mathrm{sep}}$. Write $T_m$ and $T_g$ for the split geometric tori of the
pinnings of $m$ and $g$ (the tori of `m.pin.toSplitPinning` and
`g.pin.toSplitPinning`), $B$ and $W$ for the quotient torus `Q.pair.B` and the
neutral fixed torus `Q.torus.W` over $F$, and $B_K$, $W_K$ for their base
changes. Write $\pi$ for `L.T.π` and $g_*$ for the lattice map `L.C.g`. A chart
pair `U` consists of isomorphisms $U_1:T_m\cong B_K$ and $U_2:T_g\cong W_K$
(`U.first`, `U.second`).

For a tangent vector $t$ of a split torus, `StableToralClassProof.coord t χ` is
the $\epsilon$-coefficient of the character value $\chi(t)$, and the sets
`diagramTorusImages` prescribe these coordinates. Two results of
`Langlands.Endoscopy.Weighted.StableToralClassProof` drive the argument: every
toral point is the coordinate vector of a tangent vector
(`StableToralClassProof.exists_coord`), and a tangent vector of a split torus is
determined by its coordinates (`StableToralClassProof.coord_injective`).

From the differential `R` the proof uses the character comparison `R.endoChar`
with its pairing identity `R.pairB`, the tangent identification `R.tangent`, its
evaluation `R.evalB`, the inverse differential `R.inverse` and the description
`R.forward` of `R.inverse⁻¹` as the differential of $w\circ\pi:W\to B$. The
fields `pairW`, `rational` and `evalW` are not needed.

## Auxiliary lemmas (namespace `DiagramUnramifiedSplittingProof`)

- `exists_iso_of_cocharacterEquiv`: a linear isomorphism $e$ between the
  cocharacter lattices of two split tori over a field is induced by an
  isomorphism of the tori. `IsSplitTorus.exists_hom_of_cocharacterMap` gives
  homomorphisms inducing $e$ and $e^{-1}$; both composites induce the identity on
  cocharacters, so they are identities by
  `IsSplitTorus.hom_ext_of_cocharacters_over_field`.
- `TransferFactor.ConjugatingIsoRoots.groupIso`: the isomorphism of underlying group schemes of an isomorphism of
  commutative group schemes.
- `isSplit_B`, `isSplit_W`: $B_K$ and $W_K$ are split, by
  `GaloisPinningData.isSplitTorus_separableClosure` applied to the torus part of
  the maximality hypotheses `Q.pair.maxB` and `Q.torus.maximal`.
- `latticePairing_comp`: for a homomorphism $f:T\to T'$, a character $\chi$ of
  $T'$ and a cocharacter $\nu$ of $T$,
  $\langle f\circ\chi,\nu\rangle_T=\langle\chi,\nu\circ f\rangle_{T'}$
  (associativity of composition in `latticePairing`).
- `toralPoint_map`: a form of `DiagramToralTransportProof.toralPoint_transport`
  for an arbitrary linear map $e:D.Y\to D'.Y$ of based data. If
  $\langle\psi,l\rangle_D=\langle\chi,e(l)\rangle_{D'}$ for all $l$, then
  `diagramToralPoint D K x ψ = diagramToralPoint D' K ((1 ⊗ e) x) χ`. The proof
  is induction on the tensor $x$ (`TensorProduct.inductionOn`), with
  `DiagramLieCoverLattice.toral_tmul` on pure tensors.
- `targetMap_id`: the identity induces the identity on dual-number kernels.
- `quotientHom`: the base change $(w\circ\pi)_K:W_K\to B_K$ as a homomorphism of
  commutative group schemes.

## Existence of charts (`nonempty_charts`)

Assume $C.\theta=$ `L.T.θ`. The endoscopic coordinates `C.endoscopic Q` are
bijective (`P.bijective`). Their inverse is a lattice isomorphism from the
cocharacters of $T_m$ to those of $B_K$. Both tori split (`m.pin.isSplitTorus`,
`isSplit_B`), so `exists_iso_of_cocharacterEquiv` realizes it by an isomorphism
$U_1$, and `first_eq` holds by construction.

For the second chart, `L.C.fixed` says that the range of $g_*$ is the fixed
lattice of the twist by `L.T.θ`. `P.image` says the same of the range of
`C.fixed Q` and the twist by $C.\theta$. The two twists agree, so the ranges
agree. Since $g_*$ (`L.C.inj_g`) and `C.fixed Q` (`P.injective`) are injective,
this gives a lattice isomorphism $e_2$ from the cocharacters of $T_g$ to those of
$W_K$ with `C.fixed Q (e₂ u) = L.C.g u`. Again
`exists_iso_of_cocharacterEquiv` (`g.pin.isSplitTorus`, `isSplit_W`) realizes
$e_2$ by an isomorphism $U_2$, and `second_eq` holds.

## Maximality (`isMaximal_source`, `isMaximal_target`)

The inclusion $b:B\to E$ is a maximal torus (first component of
`Q.pair.splitB`), and $E$ is connected reductive (`Q.pair.redE`), hence smooth
and affine. By `maximalTorusBaseChange` the base change $b_K$ is a maximal torus
of $E_K$. `IsMaximalTorus.iso_comp` with `TransferFactor.ConjugatingIsoRoots.groupIso U.first` then shows that
`U.source` $=U_1\circ b_K$ is maximal. The same argument applies to
$a:W\to D$ (`Q.torus.maximal`, with $D$ connected reductive by `Q.point.red`) and
`U.target` $=U_2\circ a_K$.

## The source image (`exists_firstPoint`, `source_image`)

Let $v$ be `diagramFirstCoordinates Ω L.T (x, y)` and let $w$ be the tangent
vector of $B_K$ corresponding to `R.tangent v` under
`Lie.kernelBaseChangeEquiv`. Put $t_1=(U_1^{-1})_*w$, so that $(U_1)_*t_1=w$
(`targetMap_comp`, `targetMap_id`).

At a character $\chi$ of $T_m$, the coordinate of $t_1$ is that of $w$ at
$U_1^{-1}\circ\chi$ (`Lie.characterValue_comp`). With
$\chi'=$ `R.endoChar.symm (U₁⁻¹ ∘ χ)`, `R.evalB` identifies this with
`diagramToralPoint m.datum K v χ'`. For every cocharacter $l$ of $T_m$,
`R.pairB` at $u=l\circ U_1$, `first_eq` and `latticePairing_comp` give
$\langle\chi',l\rangle=\langle U_1^{-1}\circ\chi,l\circ U_1\rangle=\langle\chi,l\rangle$.
Here the root datum of the pinning pairs characters with cocharacters by
`latticePairing` (the first component of `isRootDatum`). Then `toralPoint_map`
with $e=\mathrm{id}$ shows that the coordinates of $t_1$ are
`L.sourcePoint x y` (`exists_firstPoint`).

Any member of the source image set comes from a tangent vector of $T_m$ with
these coordinates, hence from $t_1$ itself by `coord_injective`. Its image is
$db\,(R.\mathrm{tangent}\,v)$, which is `sourceVector`. This uses
`U.source` $=U_1\circ b_K$, `targetMap_comp`, $(U_1)_*t_1=w$ and
`Lie.kernelBaseChangeEquiv_target`.

## The target image

- `chart_lattice`: put $\varphi=U_2\circ(w\circ\pi)_K\circ U_1^{-1}:T_g\to T_m$.
  Assume `C.projection = L.T.π`. Then $l\circ\varphi=\pi(g_*(l))$ for every
  cocharacter $l$ of $T_g$. Indeed `P.square` at $l\circ U_2$, with `second_eq`
  and the hypothesis, reads
  $\pi(g_*(l))=$ `C.endoscopic Q` $(l\circ U_2\circ(w\circ\pi)_K)$. By
  `first_eq`, $l\circ\varphi$ is `C.endoscopic Q` of
  $l\circ\varphi\circ U_1=l\circ U_2\circ(w\circ\pi)_K$.
- `targetMap_eq_of_lattice`: let $\varphi:T_g\to T_m$ satisfy
  $l\circ\varphi=\pi(g_*(l))$ for all $l$, and let $(s,z)$ satisfy
  `IsDiagramSplitting`. Let $t_1$ have the coordinates `L.sourcePoint x y` and
  let $t_2$ have those of `diagramToralPoint g.datum K u`, where
  $u=$ `diagramSecondCoordinates K L.C (s x, z y)`. Then $\varphi_*t_2=t_1$.
  The coordinate of $\varphi_*t_2$ at $\chi$ is that of $t_2$ at
  $\varphi\circ\chi$. By `toralPoint_map` with $e=\pi\circ g_*$ (the hypothesis
  comes from `latticePairing_comp` and the lattice identity) it is
  `diagramToralPoint m.datum K ((1 ⊗ π)((1 ⊗ g_*) u)) χ`. By
  `IsDiagramSplitting` this vector is $v$, so the coordinate is that of $t_1$;
  conclude by `coord_injective`.
- `inverse_eq_of_forward`: a tangent vector $\tau$ of $W$ with
  $d(w\circ\pi)(\tau)=Y$ is `R.inverse Y`, because
  `R.inverse⁻¹` $=d(w\circ\pi)$ (`R.forward`).
- `exists_secondPoint`: choose $t_2$ by `exists_coord` and let $\tau$ be the image
  of $(U_2)_*t_2$ in the kernel of $W$ under `Lie.kernelBaseChangeEquiv`. From
  $U_2\circ(w\circ\pi)_K=\varphi\circ U_1$, `targetMap_comp` and
  $\varphi_*t_2=t_1$, the vector $(w\circ\pi)_{K*}(U_2)_*t_2$ equals
  $(U_1)_*t_1=w$. Transporting by `Lie.kernelBaseChangeEquiv_target` gives
  $d(w\circ\pi)(\tau)=R.\mathrm{tangent}\,v$, so
  $\tau=R.\mathrm{inverse}(R.\mathrm{tangent}\,v)$ by
  `inverse_eq_of_forward`.
- `target_image`: by `Q.torus.square` and functoriality of base change,
  `U.target` $\circ\, i_K=U_2\circ(w\circ s)_K$. The image of $t_2$ is therefore
  $d(w\circ s)(\tau)$ (`targetMap_comp`, `Lie.kernelBaseChangeEquiv_target`),
  which is `targetVector`. Any member of the set comes from $t_2$ by
  `coord_injective` for $T_g$.

## Assembly

`realizes` combines maximality with the two image computations for every
splitting. `diagramUnramifiedSplitting` returns `nonempty_charts` (which uses
the twist hypothesis) and `realizes` (which uses the projection hypothesis).

## Imports

Besides the statement module, the proof uses
`Langlands.Endoscopy.Weighted.DiagramToralTransportProof` (`targetMap_comp`,
and through it `StableToralClassProof` and `DiagramLieCoverLattice`),
`Langlands.GroupScheme.Torus.SplitSubtorusRetract`
(`IsSplitTorus.exists_hom_of_cocharacterMap`) and
`Langlands.GroupScheme.Reductive.AbsoluteStarAction`
(`GaloisPinningData.isSplitTorus_separableClosure`), whose imports also supply
`maximalTorusBaseChange`.
