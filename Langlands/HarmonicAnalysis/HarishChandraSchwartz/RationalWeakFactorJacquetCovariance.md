# Jacquet covariance of a descended weak-expansion factor

The section `Descent` (namespace `Langlands.HarishChandraSchwartz.WeakExpansion`) has the data
of `cFactorOfMap` in the module `RationalWeakContinuedFactorJacquet`. These are an outer
cocharacter \(\alpha\) with \(\theta\) the composite of \(\alpha\) and the torus embedding, and
a proof `hα` that the centralizer of \(\theta\) is the standard Levi of `I'`. They also include
a smooth representation \(B\) of the standard Levi \(M_1\) and an intertwiner \(J\) between the
two auxiliary Levi-normalized inductions of the conjugate of \(B\). The map `cFactorOfMap`
composes, in this order, the translation, the input normalization, \(J\), the inverse output
normalization, the restriction and the stage change.

- `standardLeviPoints_eq_levi`: the standard Levi points of `I'` are the Levi points
  `DynamicOppositeStandardIntertwining.levi θ` of the outer cocharacter.
- `pointEquiv_symm_standardLevi`: on a standard Levi point \(m\), the inverse of the point
  identification `RepresentedDynamicTransport.pointEquiv` of the centralizer of \(\theta\) is
  the inverse of `leviRationalPointHomeomorph`.
- `cFactorOfMap_radical`: `cFactorOfMap` is invariant under the radical
  `radical θ` of the outer parabolic.
- `cFactorOfMap_levi`: for \(m\) in the Levi of \(\theta\),
  \[
  \mathrm{cFactorOfMap}(\rho(m)v)=\delta_\theta^{1/2}(m)\cdot\rho_L\bigl(e^{-1}(m)\bigr)\,
  \mathrm{cFactorOfMap}(v),
  \]
  with \(\rho\) the action of the source normalized induction of \(B\), \(\delta_\theta^{1/2}\)
  the closed half modulus of `radical θ` and \(\rho_L\) the action of the lower normalized
  induced representation. Here \(e\) is the point identification of the
  previous item. Both lemmas use `cFactorJacquetHomOfMap_mk` to replace evaluations of
  `cFactorOfMap` by the stage change of the value on the corresponding Jacquet class.
  The radical proof identifies the two classes by the defining relation for character one.
  The Levi proof uses `normalizedJacquetFunctor_mk_levi` and the equivariance of
  `cFactorJacquetHomOfMap`. The stage change commutes with the scalar and carries the
  pulled-back action of the outer Levi to the action at the inverse point identification.
  `equiv_smul_pullback_action` proves this last identity for an intertwining equivalence
  between smooth representations of the lower group.

These identities express at the vector level the descent in the proof of Waldspurger's
Proposition V.1.1, printed p. 289. The actual normalized class and the equality identifying
its image use the first-adjointness construction in `RationalWeakContinuedFactorJacquet`.
