# Finite unramified quotients through the framed residue action

This module proves `TameQuotientStatement` as the theorem `tameQuotient`.
Let $F$ be a non-archimedean local field with residue field identified with
$k$ by a `FieldFrame`, let $B$ be a `TameFrame` over it, and write
$K = F^{\mathrm{nr}}(\pi_e)_e$ for `B.tameField`, the compositum of the
inertia fixed field $F^{\mathrm{nr}}$ (`inertiaFixedField F`) and the chosen
roots $\pi_e$ of the uniformizer.

## The residue action

The proof is organised around one continuous surjective homomorphism,
`TameFrame.residueAction`, written
$$\rho : \operatorname{Gal}(F^{\mathrm{sep}}/F) \to \operatorname{Gal}(\bar k/k).$$
It is the action on the residue field of the integers of $F^{\mathrm{sep}}$
(`residueHom F (SeparableClosure F)`), transported to $\bar k$ by
`semilinearAutCongr` along the frame coordinates
`TameFrame.closureResidue` and `FieldFrame.baseResidue`.

* `unramifiedResidueMap_bijective`: the inclusion of the residue field of
  $F^{\mathrm{nr}}$ into that of $F^{\mathrm{sep}}$ is bijective. Its source
  is algebraically closed (`fixedFieldResidueIsAlgClosure`) and the target
  is algebraic over the base residue field, so
  `IsAlgClosed.ringHom_bijective_of_isIntegral` applies. This lets the
  frame's residue identification of $F^{\mathrm{nr}}$ serve as coordinates
  on the residue field of $F^{\mathrm{sep}}$.
* `TameFrame.residueAction_continuous` and
  `TameFrame.residueAction_surjective` come from `residueHom_continuous`,
  `residueHom_surjective` and `semilinearAutCongr_continuous`.
* `TameFrame.residueAction_ker`: the kernel of $\rho$ is
  `separableInertia F`, by `separableInertia_eq_ker`.
* `TameFrame.residueAction_residue`: if $g(x) = y$ for integers $x, y$ of
  $F^{\mathrm{nr}}$, then $\rho(g)$ sends the coordinate of
  $\bar x$ to that of $\bar y$.

## Normality and the operator of an automorphism

* `apply_mem_inertiaFixedField`: every $g$ preserves $F^{\mathrm{nr}}$,
  since inertia is normal (`separableInertia_normal`).
* `TameFrame.mem_inertiaFixedField_of_pow_eq_one`: an $e$-th root of unity
  with $p \nmid e$ lies in $F^{\mathrm{nr}}$. It is integral
  (`mem_integers_of_pow_eq_one`), an inertia element fixes its residue, and
  two $e$-th roots of unity with the same residue are equal when $e$ is a
  unit (`eq_of_pow_eq_one_of_sub_mem`).
* `TameFrame.rootRatio g e` is $g(\pi_e)/\pi_e$. The denominator is nonzero
  by [`TameFrame.root_ne_zero`](TameRootNonzero.md). The ratio is an $e$-th
  root of unity because $\pi_e^e$ is the uniformizer of $F$; hence it is an integer of
  $F^{\mathrm{nr}}$, and these ratios are compatible in $e$
  (`TameFrame.rootRatio_compatible`, from `TameFrame.compatible`).
* `TameFrame.map_tameField_le` and the instance `TameFrame.normal`: since
  $g$ preserves $F^{\mathrm{nr}}$ and $g(\pi_e) = (g(\pi_e)/\pi_e)\,\pi_e$,
  every $g$ maps $K$ into itself, so $K/F$ is normal by
  `IntermediateField.normal_iff_forall_map_le'`.
* `TameFrame.operatorOf g` is the `TameOperator` with first coordinate
  $\rho(g)$ and second coordinate the family of residue coordinates of the
  ratios $g(\pi_e)/\pi_e$ (`TameFrame.rootFamily`). By
  `TameFrame.operatorOf_realizes` it realizes the restriction
  `g.restrictNormal B.tameField`.
* `TameFrame.residueAction_eq_of_realizes`: if any operator $\tau$ realizes
  an automorphism $\sigma$ of $K$ that agrees with $g$ on $K$, then
  $\tau$'s first coordinate is $\rho(g)$. Both act on residue coordinates of
  integers of $F^{\mathrm{nr}}$ in the same way, and these coordinates
  exhaust $\bar k$.

Together these give `TameFrame.matchesQuotient_iff`:
`B.MatchesQuotient π π₀` holds exactly when $\pi = \pi_0 \circ \rho$.

## The correspondence

* From $\pi$ to $\pi_0$: since $\ker \rho$ is inertia and lies in
  $\ker \pi$, the map $\pi$ factors through the surjection $\rho$
  (`MonoidHom.liftOfRightInverse`). The factor $\pi_0$ is surjective. Its
  kernel is the image of the open, hence closed and compact, subgroup
  $\ker \pi$ under $\rho$, so it is closed. It has finite index because
  $\Gamma$ is finite, so it is open
  (`Subgroup.isOpen_of_isClosed_of_finiteIndex`). Uniqueness holds because
  $\pi_0 \circ \rho = \pi$ determines $\pi_0$ on the image of the
  surjection $\rho$.
* From $\pi_0$ to $\pi$: take $\pi = \pi_0 \circ \rho$. It is surjective, its
  kernel is the preimage of an open set under the continuous $\rho$, and it
  contains inertia $= \ker \rho$. Uniqueness is
  `TameFrame.matchesQuotient_iff`.

The mathematics is the identification of the unramified quotient of the
Galois group with $\operatorname{Gal}(\bar k/k)$ through the residue field,
as in Serre, *Local Fields*, Chapter I, §7, and Chapter III, §5, in the
coordinates of
Waldspurger, *Endoscopie et changement de caractéristique*, §1.3, and
*Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §1.4. The Lean proof does not use `TameOperatorStatement`; it
proves directly the normality of $K/F$ and the existence of a realizing
operator for every restriction, which is all this statement needs.
