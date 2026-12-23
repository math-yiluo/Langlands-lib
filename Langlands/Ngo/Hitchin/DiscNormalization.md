# The normalized split cameral cover over a formal disc

The module `Langlands.Ngo.Hitchin.DiscNormalization` states one proposition,
`SplitComponent.DiscNormalizationStatement`, and does not prove it.

## Setting

`A : SplitComponent X π F α hπ a t r L` is a marked component of the normalization
$\nu : Z \to \tilde X$ of the split cameral cover
$\tilde X = $ `splitCameralCover X P π a`, the fibre product over the curve family of the
cameral cover `cameralCover X π a` and the splitting cover $P$
(`Langlands/Ngo/Hitchin/SplitCameral.lean`). The curve lies over a field $k_0$ and the
parameter over an algebraically closed field $k$ of good characteristic for a base `β` of
the reduced root datum $R$. $d$ is a `FormalDisc` of the curve family, and $q = $
`d.map ≫ a.left` is the induced $k[[t]]$-point of the twisted base $C$.

## Hypotheses on the disc

An arc $\gamma :$ `toralInvariants k R →ₐ[k] k[[t]]` with nonzero discriminant whose cameral
algebra $B_\gamma$ is finite over $k[[t]]$, a lift $f_0$ of the disc to $P$, and
$y : \operatorname{Spec} B_\gamma \to T$ such that

* the square formed by $y$, $\operatorname{Spec} B_\gamma \to \operatorname{Spec} k[[t]]$,
  $\pi$ and $q$ is cartesian, and
* for every $w \in W$, pulling back along `Local.cameralAction γ w⁻¹` turns $y$ into its
  translate by the coordinate `F.coord w` read through $f_0$.

These are the conditions in the body of `IsCameralDisc α π F q γ`
(`Langlands/Ngo/Hitchin/CameralDisc.lean`) for the witnesses $f_0$ and $y$.

## Conclusion

A map $f : \operatorname{Spec} \tilde B_\gamma \to Z$ from the spectrum of the normalized
cameral algebra `Local.normalizedCameral γ` exists, lying over $d$ (`hf`), such that

* $\tau(w)^{-1} \circ f = f \circ$ `Spec.map (Local.normalizedAction γ w)` for $w \in W$,
  where $\tau(w)$ is the automorphism `A.τ (SemidirectProduct.inl w)`;
* `IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) d.map A.τ f hf SemidirectProduct.inl`:
  translates of $f$ by representatives of the cosets of $W$ in $W \rtimes D$ present
  $Z \times_{X_k} \operatorname{Spec} k[[t]]$ as a disjoint union of copies of
  $\operatorname{Spec} \tilde B_\gamma$;
* $\nu \circ f$ has cameral coordinate $y$ and splitting cover coordinate $f_0$ after
  composition with `Local.cameralNormalizationMap γ`.

## Mathematical origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8.1: on a completed disc the
normalized cameral cover is the normalization of the cameral algebra of the arc. Over the
disc the splitting cover is the disjoint union of the $D$-translates of $f_0$, so
$\tilde X$ over the disc is the disjoint union of the corresponding translates of
$\operatorname{Spec} B_\gamma$. Normalization commutes with this completion
(`lift_completed_cameral` in `Langlands/Ngo/Hitchin/FramedDiscSum.lean`, from
`Defect.normalization_completed` and `Local.cameralSchemeNormalization_iso`). The map $f$,
its equation over $d$ and the first two conclusions are the inputs `f`, `hf`, `hfρ` and `hn`
of `SplitComponent.discFixedPointIso`.
