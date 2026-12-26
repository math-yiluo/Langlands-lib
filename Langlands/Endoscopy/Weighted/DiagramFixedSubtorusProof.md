# Proof: the neutral fixed torus in an unramified diagram

```lean
theorem diagramFixedSubtorus : DiagramFixedSubtorusStatement.{u}
```

`DiagramFixedSubtorusStatement`, from [`DiagramFixedSubtorus`](DiagramFixedSubtorus.md),
concerns a connected reductive group \(G\) over a nonarchimedean local field \(F\) of
characteristic zero. \(G\) satisfies `WaldspurgerGroupBound` and has a reductive model
\(M\). The automorphism \(\alpha\) has finite order prime to the residue characteristic
and extends to an automorphism of \(M\). The map \(i : D \to G\) is the neutral fixed
group of \(\alpha\), and \(N\) is a reductive model of \(D\) cut out by intersection
with \(M\) (`IsIntersectedModel i N M`). The map \(s : S \to G\) is a maximal torus with
a reductive model \(P\) cut out by intersection with \(M\) (`IsIntersectedModel s P M`)
and an automorphism \(\beta\) satisfying \(s \circ \beta = \alpha \circ s\).
Composites are written right to left: \(s \circ \beta\) is Lean's `β.asIso.hom ≫ s`.
Finally, \(s\) has a regular direction fixed by \(\beta\) (`HasFixedRegularDirection`).
The statement provides a `DiagramFixedSubtorus i s β M N P`. The proof takes \(W\) to be
the neutral fixed group \((S^\beta)^\circ\) and its model to be the model of a neutral
fixed group from `integralFixed`, applied to \(S\), \(P\) and \(\beta\). The steps
below follow the Lean proof.

## Helper results (namespace `DiagramFixedSubtorusProof`)

- `aut_pow_eq_one`: if \(s\) is a monomorphism with \(s \circ \beta = \alpha \circ s\)
  and \(\alpha^m = 1\), then \(\beta^m = 1\). Powers stay intertwined
  (`CentralizerModelReduction.aut_pow_comm`), and \(s\) is then cancelled
  (`FixedLeviCentralizerProof.cancel_mono_hom`).
- `range_le_endomorphismFixedSubgroup`: for an endomorphism \(e : G \to G\), a
  homomorphism \(g : K \to G\) with \(e \circ g = g\) (Lean's `g ≫ e = g`) has image in
  `endomorphismFixedSubgroup e`.
- `isMaximalTorus_lift`: let \(w : W \to S\) be the neutral fixed group of \(\beta\),
  closed and a torus. Let \(a : W \to D\) satisfy \(i \circ a = s \circ w\), and let
  \(S\) represent `torusCentralizer (w ≫ s)`. Then \(a\) is a maximal torus of \(D\).
  The map \(a\) is closed because \(i\) and \(s \circ w\) are
  (`IsClosedSubgroup.of_comp`). Let \(T'\) be a closed torus \(i' : T' \to D\) with
  \(i' \circ f = a\). Since \(T'\) is commutative and contains the image of \(W\), the
  image of \(i \circ i'\) centralizes \(W\) (`range_le_torusCentralizer_of_factor`). It
  therefore lifts to \(g : T' \to S\) (`IsRepresentedBy.liftOfLE`). The lift is fixed
  by \(\beta\), that is \(\beta \circ g = g\): cancel \(s\), use
  \(s \circ \beta = \alpha \circ s\) and \(\alpha \circ i = i\)
  (`comp_hom_eq_of_isConnectedFixed`). A torus is connected, so \(g\) factors through
  \(W\) (`exists_lift_of_isConnectedFixed`), say \(g = w \circ h\). Cancelling the
  monomorphisms \(s, w\) and \(i, i'\) shows that \(h\) is a two-sided inverse of
  \(f\). The argument follows `FixedTorusCentralizer.isMaximalTorus_of_torusCentralizer`.
- `centralizer_isRepresentedBy`: if \(s\) is a monomorphism, \(w\) is the neutral fixed
  group of \(\beta\), and `HasFixedRegularDirection s β` holds, then \(s\) represents
  `torusCentralizer (w ≫ s)`. One inclusion is `range_le_torusCentralizer_of_factor`.
  For the other, let \(K\) be the separable closure. Base change to \(K\) is faithfully
  flat and quasi-compact (`fieldExtension_fpqc`), so it suffices to prove the inclusion
  after base change (`SubgroupFunctor.baseChange_le_range_iff`). There the centralizer
  of \(W\) is the centralizer of \(W_K\) (`torusCentralizer_baseChange`), and the range
  of \(s_K\) is the base change of the range of \(s\)
  (`SubgroupFunctor.range_baseChangeHom`). By hypothesis, this range is the
  centralizer of the fixed cocharacter \(\nu\). It remains to see that \(\nu\) factors
  through \(W_K\), for then the centralizer of \(W_K\) lies in that of \(\nu\)
  (`torusCentralizer_le_of_factor`). Write \(w = f_C \circ j\), where \(f_C\)
  represents the fixed subgroup functor of \(\beta\) and \(j\) is an open immersion.
  After base change, \(f_C\) represents the fixed subgroup functor of \(\beta_K\)
  (`IsRepresentedBy.baseChange`,
  `FiniteOrderFixedComponent.endomorphismFixedSubgroup_baseChange`). So \(\nu\) lifts
  through \((f_C)_K\). The base change \(j_K\) is still an open immersion
  (`isOpenImmersion_baseChange_map`), and \(\mathbb{G}_m\) is connected, so the lift
  factors through \(j_K\) (`exists_lift_of_isOpenImmersion`). The proof does not use
  connectedness of \(W_K\).
- `homInv`, `exists_isIso_hom`: if an automorphism of \(M\) extends \(\alpha\), then
  \(\beta\) extends to an automorphism of \(P\). The map \(e : P \to M\) over \(s\) is
  a closed immersion. Let \(f : M \to M\) extend \(\alpha\). The composite
  \(f \circ e\) lies over \(\alpha \circ s = s \circ \beta\), and the composite
  \(f^{-1} \circ e\) (`homInv`) lies over \(\alpha^{-1} \circ s = s \circ \beta^{-1}\).
  Both factor through \(e\) by flatness of the model
  (`CentralizerModelReduction.exists_hom_of_isClosedImmersion`), giving model maps
  \(P \to P\) over \(\beta\) and \(\beta^{-1}\). These are mutually inverse
  (`IntegralModel.Iso.ofHoms`).
- `intersected`, `closed_lift`: a closed model morphism \(N \to M\) over \(i\) whose
  source \(N\) is reductive gives an intersected model `IsIntersectedModel i N M`
  (`IntegralModel.Hom.integralPoints_eq_comap`, `unramifiedUnit_eq_comap`); the
  reductivity of \(N\) is a separate hypothesis. A closed
  model morphism into \(M\) over a map that factors through \(i\) factors through a
  closed model morphism into \(N\) (`exists_hom_of_isClosedImmersion`,
  `IntegralModel.Hom.hom_eq`).
- `split_unramified`: a commutative group with a reductive model splits over the
  inertia fixed field. Its model is a relative torus
  (`relativeTorus_of_commutative_reductive`), and its special fibre is a torus, so
  `IntegralModel.exists_isIso_genericSplitTorusHom_baseChangeUnramified` applies.

## Main proof

1. Write \(\alpha^m = 1\) with \(m > 0\) prime to the residue characteristic. Then
   \(\beta^m = 1\) (`aut_pow_eq_one`). Next, \(S\) is connected reductive
   (`IsTorus.isConnectedReductive_of_fieldSplitting`). It also satisfies
   `WaldspurgerGroupBound` (`waldspurgerGroupBound_of_isClosedSubgroup`). Finally,
   \(\beta\) extends to an automorphism of \(P\) (`exists_isIso_hom`).
2. `primeToFixed` applied to \(G\) and \(\alpha\) shows that \(i\) is closed. Applied
   to \(S\) and \(\beta\), it gives a neutral fixed group \(w : W_0 \to S\), closed and
   connected reductive. As a closed subgroup of the commutative group \(S\), \(W_0\) is
   commutative (`isCommMonObj_of_mono`). A solvable connected reductive group is a
   torus (`IsConnectedReductive.isTorus_of_isSolvableGroupScheme`). This gives the
   commutative group scheme \(W\) and the field `fixed`.
3. The map \(s \circ w\) is fixed by \(\alpha\): from \(\beta \circ w = w\) and
   \(s \circ \beta = \alpha \circ s\) one gets \(\alpha \circ s \circ w = s \circ w\). Since
   \(W\) is connected, the map factors through \(D\)
   (`exists_lift_of_isConnectedFixed`). This gives \(a\) and the field `square`.
4. The field `centralizer` comes from `centralizer_isRepresentedBy`, and `maximal`
   from `isMaximalTorus_lift`.
5. `integralFixed` applied to \(S\), \(P\), \(\beta\) and \(w\) gives a reductive model
   \(Q\) of \(W\) and a closed model morphism \(Q \to P\) over \(w\). This gives
   `modelS`. The composite with the closed morphism \(P \to M\) gives `modelG`. Its
   factorization through \(N\) (`closed_lift`) gives `modelD`. Finally,
   `split_unramified` applied to \(Q\) gives `unr`.
