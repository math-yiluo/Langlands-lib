# The action of a pinned Weil section on matrix points

`Langlands.Endoscopy.Cover.PinnedDualGroup.weilSection` proves
`PinnedDualGroup.WeilSectionStatement`. For a section satisfying
`IsPinnedWeilSection`, it verifies the two conjugation formulas used in the
matrix realization. The Weyl correction follows the convention of
Langlands and Shelstad, *On the Definition of Transfer Factors*, §2.6, as
encoded in `weylOnDual` and `dualAct`.

Fix \(w\) and take the pinned automorphism \(\theta\) that realizes
conjugation by the section matrix \(s(w)\). For a simple root index \(i\)
on the original side, the root datum equivalence of \(D\) gives an index
\(a\) of the complex pinning. Take the image of \(a\) under
`θ.simpleIndex` and transport it back by the same root datum equivalence.
The resulting index \(i'\) is simple. The lemma
`SplitPinning.Iso.map_rationalPoint` identifies the two normalized
parametrizations at the same scalar \(c\). Applying the matrix
representation gives
\[
 s(w)x_i(c)s(w)^{-1}=x_{i'}(c).
\]

For the torus formula, let \(e\) be the weight map to the original
cocharacter lattice \(Y\). Write \(A\) for the action on \(Y\) of
\(q(w)^{-1}\) and \(C\) for the contravariant coweight map of the
inverse Weyl element \(\omega^{-1}\) in the section hypothesis.
That hypothesis says \(e(\theta^*\chi)=A(C(e(\chi)))\). Evaluating
each character \(\chi\) on the image of the torus point for \(t\)
therefore gives \(t(A(C(e(\chi))))\), by `characterValues_map_groupHom`
and `PinnedDualGroup.characterValues_torusPoint`. Since characters
separate the points of the split torus
(`IsSplitTorus.eq_of_characterValues_eq`), the transported point is the
point for \(t\circ A\circ C\), which is
\(\operatorname{weylOnDual}(\omega^{-1},\operatorname{dualAct}(q(w),t))\)
by definition.
`SplitPinning.Iso.map_inclusion` then yields
\[
 s(w)j(t)s(w)^{-1}
  =j\bigl(\operatorname{weylOnDual}(\omega^{-1},
          \operatorname{dualAct}(q(w),t))\bigr).
\]
