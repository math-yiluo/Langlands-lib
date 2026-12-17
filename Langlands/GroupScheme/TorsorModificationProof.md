# Gluing framed torsors by étale excision

`torsorModificationStatement` proves `TorsorModificationStatement` by
applying `etaleExcisionStatement` to the given open subgroup and
Nisnevich square. This gives an equivalence of groupoids via the restriction functor
\(F = \texttt{restrictPatch}\ G\ i\ j\). The group is flat and locally of
finite presentation, so its regular left action defines a trivial fppf
torsor \(R\).

## Frames and the direction of the transition

A frame of \(P\) over \(U\) can be given either as an equivariant
isomorphism \(a:R_U\to P_U\) or as a section \(s:U\to P\).
`Modification.frame` passes from the first description to the second by
`trivializationEquiv` followed by the pullback adjunction. Its value is the
image of the unit projected to \(P\). Postcomposition by a pulled back
isomorphism acts on the section by that isomorphism (`frame_map`).
Restriction to \(K\) sends the section to \(i^*s\) (`frame_restrict`).
For this last identity the proof compares both projections of the unit
under the iterated pullback comparison, then projects the trivialization
to \(P\).

Let \(c_g:R_K\to R_K\) be the frame corresponding to \(g\in G(K)\).
Equivariance makes this right translation by \(g\). For any frame \(a_K\)
on \(K\), the composite \(a_K\circ c_g\) sends the unit to
\(g\cdot a_K(1)\) by `frame_comp`. The overlap arrow of a patch runs from
\(U\) to \(D\), so `Modification.patch` uses \(c_g^{-1}\) between the two
regular torsors, with the canonical pullback comparisons on either side.
For trivializations \(a,b\) on the two pieces, the patch square for an
arrow to \(F(P)\) becomes
\[
  i^*a = (j^*b)\circ c_g^{-1}.
\]
Cancelling the comparisons and evaluating \(j^*b=(i^*a)\circ c_g\) at the
unit gives precisely \(j^*t = g\cdot i^*s\). Injectivity of evaluation
gives the converse (`comm_iff`).

## Gluing and functoriality

Essential surjectivity gives a torsor \(P\) and an isomorphism from this
patch to \(F(P)\). Its components supply the required frames. Two sets of
specified frames give arrows \(v,w\) from the same patch to \(F(P),F(Q)\).
By `frame_map`, an arrow \(e:P\to Q\) preserves both frames exactly when
\(F(e)\circ v=w\). Fullness lifts \(w\circ v^{-1}\), and cancellation of
\(v\) followed by faithfulness proves uniqueness.

`IsModification.changeFrame` replaces \(t\) by \(h\cdot t\), giving the
transition \((j^*h)g\) by associativity. `IsModification.pullback` pulls
back both sections. The action is defined using the product comparison of
the pullback functor, so `Functor.Monoidal.lift_μ` identifies the action on
the pulled back pair with the pullback of the original action. These two
arguments work on arbitrary spans.
