# Computing the volume by the two component groups

`Langlands.Stabilization.Descent.tamagawaComparison` proves
`TamagawaComparisonStatement`, the reduced volume identity (7) and the
lemma of VII.7.13 in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, pp. 908–910. The proof computes the total real
measure \(\mu(X)\) of the finite measure space in two ways and compares
the results.

**Local components.** The private lemma `component_volume` treats a
finite group \(Q\) and a map \(p\colon X\to Q\) with measurable fibres,
where each \(q\in Q\) has a measure-preserving map \(e\) with
\(p(e(y))=p(y)\,q\). By right cancellation, \(e^{-1}(p^{-1}(q))\) is
the identity fibre \(p^{-1}(1)\), so all fibres have the same measure.
Summing the real measures of the finitely many fibres
(`MeasureTheory.sum_measureReal_preimage_singleton`) gives
\(\mu(X)=|Q|\,\mu(p^{-1}(1))\). With \(Q=\operatorname{im}c\times Z\)
this is
\[
  \mu(X)=|\operatorname{im} c|\,|Z|\,\mu(p^{-1}(1)).
\]

**Rational components.** The private lemma `rational_volume` first shows
\([L:H\cap L]=[G:H]\): since \(H\) is normal, `Subgroup.relIndex_sup_left`
gives \([L:H\cap L]=[H\vee L:H]\), and \(H\vee L=G\). The formula
`MeasureTheory.IsFundamentalDomain.measure_eq_card_smul_of_smul_ae_eq_self`
for the fundamental domain \(t\) of the action of \(L/(H\cap L)\),
applied to the invariant set \(X\), then gives
\(\mu(X)=[G:H]\,\mu(t)\).

**Conclusion.** Equating the two values of \(\mu(X)\), `Nat.card_prod`
splits \(|\operatorname{im}c\times Z|\) and `Subgroup.index_ker`
replaces \(|\operatorname{im}c|\) by the local index \([J:\ker c]\).
Substituting \(v_H=\mu(p^{-1}(1))\,|C|\,|Z|\) and cancelling the
nonzero factors \([G:H]\) and \(|C|\) gives (7),
\[
  \mu(t)=[G:H]^{-1}|C|^{-1}[J:\ker c]\,v_H .
\]
Substituting \(\tau_H=\kappa v_H\), \(\tau_I=x\kappa\mu(t)\) and (7)
gives the second conclusion
\(\tau_I=\tau_H\,x\,[G:H]^{-1}[J:\ker c]\,|C|^{-1}\) by a ring
identity.

The source follows a different order on pp. 909–910: it decomposes the
double quotient along representatives of the local components at
\(V''\), passes from \(V''\) to \(V\) by (2), and identifies
\([\Xi_I:\Xi_{H_0}]\) with \([I(F):H_0(F)]\) by (3). The statement
records these steps as its hypotheses, so the Lean proof only has to
count fibres and translates of the fundamental domain.
