# The normalized split cameral cover over a formal disc

`Langlands.Ngo.Hitchin.discNormalization` proves
`Langlands.Ngo.Hitchin.SplitComponent.DiscNormalizationStatement` from the module
`Langlands.Ngo.Hitchin.DiscNormalization`, with the universe parameters `u`, `w`, `e`
in the statement's order.

## The statement

Work under the hypotheses of `DiscNormalizationStatement` with marked normalization
$A$. In particular, $X$ is a smooth proper curve over $k_0$, $\pi$ is finite,
$P \to X$ is finite étale, and the deck sections satisfy `F.IsSplitting`.
Let $k$ be an algebraically closed field of good characteristic for the base $\beta$
of the reduced root datum $R$, and let $d$ be a formal disc of $X$ over a geometric
point $s$ with field $k$. For an arc $\gamma$ with $\gamma(\mathrm{disc}) \ne 0$,
assume that its cameral algebra $B_\gamma$ is finite over $k[[t]]$ and write
$p\colon \operatorname{Spec} B_\gamma \to \operatorname{Spec} k[[t]]$
for the structure map. Suppose
that $y$ presents the cameral cover over the disc by $p$ (a cartesian square over
$\pi$) and that $y$ is Weyl equivariant for the coordinates $F.\mathrm{coord}$ taken at
a lift $f_0$ of the disc to the frame bundle $P$. The statement gives a map $f$ from
$\operatorname{Spec}$ of the normalized cameral algebra $\tilde B_\gamma$ to the
normalization $A.Z$ of the split cameral cover that lies over $d$, $y$ and $f_0$,
is Weyl equivariant, and whose translates by coset representatives of the Weyl group
in $W \rtimes D$ present the pullback of $A.Z$ along $d$ as a finite disjoint union
(`IsInducedPresentation`).

## Generic lemmas

The namespace `Langlands.Ngo.Hitchin.DiscNormalizationProof` first proves facts about
schemes.

- `isIso_sigmaDesc_of_cover`: open immersions with pairwise disjoint ranges that
  cover the target induce an isomorphism from their coproduct. The proof uses
  Mathlib's `isOpenImmersion_sigmaDesc` and `isIso_iff_isOpenImmersion_and_surjective`.
- `range_of_isPullback`: the range of the base change of an open immersion is the
  preimage of its range.
- `isIso_sigmaDesc_of_isPullback`: if open immersions $\sigma_i\colon U_i \to Q$ have
  pairwise disjoint ranges covering $Q$ and every square
  $c_i\colon V_i \to Y$, $q_i$, $\Phi\colon Y \to Q$, $\sigma_i$ is cartesian, then the
  $c_i$ present $Y$ as the coproduct of the $V_i$.
- `Langlands.AlgebraicGeometry.AlgebraicSpace.FieldPointEtaleLift.isOpenImmersion_of_section`: a section of an étale morphism is an open immersion,
  because étale morphisms have open-immersion diagonals.
- `isClosedImmersion_of_section`: a section of a separated morphism is a closed
  immersion.
- `section_eq_of_range_meet`: two sections of a separated étale morphism over a
  connected base are equal if their ranges meet. The range of the second section is
  clopen, so it contains the connected range of the first. The first section then
  factors through the second, and the factor is the identity.

## Deck translates of a lift of the disc

Let $b\colon \operatorname{Spec} k[[t]] \to X_s$ be a disc in the fibre and $d'$ a lift
of $b$ to the splitting cover $\mathrm{splittingCover} = P \times_X X_s$. For a deck
element $\theta \in D$, `discSection` is the section of the pullback
$Q = \mathrm{splittingCover} \times_{X_s} \operatorname{Spec} k[[t]]$ given by
$d'$ followed by `FramedFibre.translation` by $\theta$. The following hold when $P$ is
étale and finite over $X$:

- `isOpenImmersion_discSection`: each `discSection` is an open immersion. It is a
  section of the base change of the étale map $P \to X$.
- `eq_of_discSection_meet`: if $k$ is algebraically closed, $F$ is splitting
  (`DeckSections.IsSplitting`), and the ranges of the sections for $\theta$ and
  $\theta'$ meet, then $\theta = \theta'$. By `section_eq_of_range_meet` the two
  sections are equal, since $\operatorname{Spec} k[[t]]$ is connected and the base
  change of the finite étale $P \to X$ is separated and étale. Restricting to the
  closed point gives two frames over a geometric point that are related by both
  $\theta$ and $\theta'$, so the uniqueness in `IsSplitting` gives
  $\theta = \theta'$.
- `exists_discSection_mem`: every point $x$ of $Q$ lies in the range of some
  `discSection`. Take the geometric point at the algebraic closure of the residue
  field of $x$. Its two frames, one from the lift $d'$ and one from $x$, are related
  by some $\theta$ (existence in `IsSplitting`). Hence the geometric point factors
  through the section for $\theta$.
- `finite_of_discSection`: the group $D$ is finite. $Q$ is affine, so it is
  quasi-compact, and the open ranges of the sections cover it. A finite subcover
  therefore exists. Each section is the only one whose range contains the image of
  the closed point, so the finite subcover contains every $\theta$.

## The main proof

1. **The lift of the disc.** The lift $f_0$ and the disc $d$ define
   $d'\colon \operatorname{Spec} k[[t]] \to \mathrm{splittingCover}$ with first
   projection $f_0$ and structure map $d$.
2. **The cameral square.** Pasting `splitCameral_isPullback` with
   `cameral_isPullback` presents the split cameral cover as a pullback of $\pi$. The
   map $y$ and $p$ followed by $d'$ lift to
   $f_Y\colon \operatorname{Spec} B_\gamma \to$ `splitCameralCover`. The square
   formed by $f_Y$, $p$, `splitCameralSnd` and $d'$ is cartesian. This follows from
   the pasting lemma `IsPullback.of_right` and the assumed square for $y$.
3. **Weyl equivariance of $f_Y$.** For $w$ in the Weyl group,
   $\rho((w,1)) \circ f_Y = f_Y \circ \operatorname{Spec}(\text{cameral action of } w^{-1})$,
   where $\rho$ acts on the split cameral cover and `Local.cameralAction γ w⁻¹`
   acts on $B_\gamma$. The proof compares the two projections of these composites.
   - The toral projection uses `SplitCameralPairProof.act_toral` and the assumed
     equivariance of $y$.
   - The frame projection uses `transform_snd` for the pulled back deck sections.
     The deck component of $(w, 1)$ is trivial (`FramedFibre.translation_one`), and
     $p$ is invariant under the cameral action.
4. **Hypotheses of the completed cameral lift.** `splitCameralSnd` is finite, being a
   base change of $\pi$. The splitting cover is finite over $X_k$ since $P$ is
   finite over $X$. As $X_k$ is proper over $k$, the structure map of the splitting
   cover is quasi-compact. It is also smooth of relative dimension one
   (`FramedFibre.curveMap_smooth`), hence locally of finite type. Together these
   properties give Noetherianity over the field $k$
   (`stacks_isNoetherian_of_locallyOfFiniteType`). The relative dimension bound
   gives topological Krull dimension at most one.
   `FormalDisc.completion_of_projected_disc`, applied to $d'$ with the
   closed immersion of the truncated disc, identifies $k[[t]]$ with the completion of
   the splitting cover at the centre of $d'$.
5. **The normalization square.** `lift_completed_cameral` (module
   `Langlands.Ngo.Hitchin.FramedDiscSum`) takes the normalization `A.normal`, the
   actions $\rho$ and $\sigma = $ `A.τ`, which commute with `A.ν` (`A.comm`), the
   cartesian square of step 2 and the equivariance of step 3. It produces
   $f = p_Z\colon \operatorname{Spec} \tilde B_\gamma \to A.Z$ such that the square
   formed by $p_Z$, `cameralNormalizationMap`, `A.ν` and $f_Y$ is cartesian and
   $p_Z$ is Weyl equivariant. From these follow the condition over $d$, the
   equivariance in the form of the statement (with $w$ replaced by $w^{-1}$), and
   the two coordinate equations for $y$ and $f_0$.
6. **The presentation.** $D$ is finite by `finite_of_discSection`. The index type is
   `ULift (Fin n)` with $n = |D|$, identified with $D$, and the representatives are
   $(1, \theta)$ for $\theta \in D$. Every $(w, \theta)$ equals
   $(1, \theta)(\theta^{-1}(w), 1)$. Let $\Phi$ be the map from the pullback of
   $A.Z$ along $d$ to $Q$ induced by `A.ν` followed by `splitCameralSnd`. It is a
   base change of `A.ν ≫ splitCameralSnd`, so each `coverLift` square over
   $(1, \theta)$ is a pullback of `discSection` for $\theta$ along $\Phi$. This is
   shown by pasting the normalization square, the cameral square, and the square in
   which $\sigma(1, \theta)$ covers the translation by $\theta$ (`act_snd` with
   `A.comm`). By `eq_of_discSection_meet` and `exists_discSection_mem`, the sections
   are open immersions with pairwise disjoint ranges that cover $Q$.
   `isIso_sigmaDesc_of_isPullback` then shows that the map from the coproduct is an
   isomorphism.
