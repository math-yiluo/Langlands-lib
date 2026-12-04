# Lifting the Steinberg relations to central extensions of the torus-defect quotient

The module `Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergLifting`
belongs to the namespace `Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg`.
It is part of the proof of
`Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalStatement`
(see [PinnedHigherRankSteinbergUniversalProof](PinnedHigherRankSteinbergUniversalProof.md)).
Its main result is `exists_hom_comp_eq_toQuot`. Let \(G\) be the torus-defect
quotient `ChevQuotient D k` of an indecomposable root system of rank at least
two, over a field that is infinite or has more than four elements. For every
central extension `q : E →* G`, the projection `toQuot D` of the Steinberg
group onto \(G\) factors as `q.comp f`. This is steps (1)–(8) of Steinberg's
proof of Theorem 10.

## Central extensions

Let `q : E →* G` be a central extension of an arbitrary group
(`IsCentralExtension q`: surjective with central kernel).

- `centralLift hq g` is a chosen preimage, `map_centralLift`.
- `liftCommutator hq g z` is the commutator of the chosen preimages. By
  `liftCommutator_eq`, it equals \([a,c]\) for any preimages \(a\) of \(g\)
  and \(c\) of \(z\) (`IsCentralExtension.commutatorElement_eq_of_map_eq`,
  Steinberg's step (2)). `map_liftCommutator` computes its image.
- `mem_center_of_map_eq_one`, `liftCommutator_mem_center`: elements over
  \(1\) are central, in particular lifted commutators of commuting elements.
- `conj_liftCommutator`: conjugation by \(e\) replaces \(g,z\) by their
  conjugates under \(q(e)\).
- `liftCommutator_mul_left` and `liftCommutator_mul_right`: the lifted
  commutator is additive in one variable when the added element commutes with
  the other variable in \(G\). `liftCommutator_mul_right_of_commute` is the
  form used for (A).
- `commute_of_liftCommutator_eq_one`, `mul_conj_of_commute`,
  `conj_mul_of_mem_center`, `conj_mul_inv`: elementary group identities.
- `eq_one_of_add_of_smul_invariant`: an additive map \(F\) from a field to a
  group with \(F(\mu t)=F(t)\) for some \(\mu\ne1\) is trivial, since
  \(F((\mu-1)s)=F(\mu s)F(-s)=1\).

## Roots and torus scalings

For a reduced root datum with finitely many roots:

- `exists_unit_ne_one_quadratic`: if \(k\) is infinite or \(|k|>4\), some
  unit \(v\) has \(v\ne1\) and \(v^2-v+1\ne0\). Apply
  `exists_unit_eval_ne_zero` to \((X-1)(X^2-X+1)\).
- `eq_of_root_eq_nsmul`: a root equal to \(i\gamma\) with \(i\ge1\) is
  \(\gamma\).
- `isEmpty_commutatorTerm_self`: there are no commutator terms for a root
  with itself, so relation (B) for \(\alpha,\alpha\) has empty right side.
- `torusScale_of_root`: torus scales are multiplicative along
  \(r=i\gamma+j\delta\).
- `exists_separating_torus` (step (6a)): for \(\delta\ne\pm\gamma\) there are
  units \(a,c\) such that \(h_\gamma(a)h_\delta(c)\) has scale \(1\) on
  \(\delta\) and scale \(\ne1\) on \(\gamma\). If
  \(\langle\delta,\gamma^\vee\rangle=0\), take \(h_\gamma(v)\) with
  \(v^2\ne1\). Otherwise take \(a=v^2\) and
  \(c=v^{-\langle\delta,\gamma^\vee\rangle}\). The scale on \(\gamma\) is
  \(v^{4-\langle\gamma,\delta^\vee\rangle\langle\delta,\gamma^\vee\rangle}\),
  with exponent in \(\{1,2,3\}\), and \(v\) is chosen by
  `exists_unit_zpow_ne_one`.

## Lifted root elements

From now on `q : E →* ChevQuotient D k` is a central extension. `M` is a
Chevalley model, the Cartan matrix is indecomposable, there are at least two
simple roots, and the character lattice is finite free.

- `torusPair_conj_x`, `torusPair_commute`: \(h_m(a)h_n(c)\) scales
  \(x_r(t)\) by
  \(a^{\langle r,m^\vee\rangle}c^{\langle r,n^\vee\rangle}\) and commutes
  with all torus words.
- `liftX hq a₀ r t` (step (3)) is
  \(X_r(t)=[\hat h_r(a_0),\hat x_r(t/(a_0^2-1))]\), the lifted commutator of a
  torus word and a root element. `map_liftX`: if \(a_0^2\ne1\), then
  \(q(X_r(t))=x_r(t)\), because
  \([h_r(a_0),x_r(u)]=x_r((a_0^2-1)u)\).
- `conj_liftX` (step (4)): conjugation by a preimage of \(h_m(a)h_n(c)\)
  scales \(X_r(t)\) like \(x_r(t)\).
- `commute_of_root_lifts`, `liftX_add` (step (7)): if the lifted
  commutators of the root elements of \(r\) vanish, then any two preimages of
  root elements of \(r\) commute, and \(X_r\) is additive.

## Preimages of commuting root elements commute (step (5))

- `liftCommutator_x_eq_one_of_commute` (steps (5), (6), (6a)): if
  \(\delta\ne\pm\gamma\) and \(x_\gamma\), \(x_\delta\) commute in \(G\),
  then \(F(t)=\) `liftCommutator hq (x D γ t) (x D δ u)` is central and
  additive. Conjugation by a preimage of the separating torus element of
  `exists_separating_torus` gives \(F(\mu t)=F(t)\) with \(\mu\ne1\), so
  \(F=1\).
- `liftCommutator_diag_of_pairing_one` (step (6b), first case): if
  \(\langle\alpha,\gamma^\vee\rangle=1\), let
  \(f(s,t)=\) `liftCommutator hq (x D α s) (x D α t)`. It is central and
  biadditive, with \(f(vs,vt)=f(s,t)\) for all units \(v\), by conjugation
  with a preimage of \(h_\gamma(v)\). Choose \(v\) by
  `exists_unit_ne_one_quadratic`. Then
  \(f(s,t)=f(vs,t)f((1-v)s,t)=f(s,v^{-1}t)f(s,(1-v)^{-1}t)=f(s,\rho t)\)
  with \(\rho=v^{-1}+(1-v)^{-1}\ne1\), so \(f=1\).
- `liftCommutator_diag_of_b2` (step (6b), second case): if
  \(\langle\alpha,a^\vee\rangle=2\) and \(\langle a,\alpha^\vee\rangle=1\),
  the root elements of \(\alpha\) commute with those of \(a\), \(c\),
  \(a+c\) (`b2_commute_alpha`). By the previous point their preimages commute.
  So the centralizer in \(E\) of a preimage of \(x_\alpha(t)\) maps onto a
  subgroup containing the roots \(a\), \(c\), \(a+c\). That subgroup contains
  \(x_\alpha(s)\) (`b2_x_mem`), so some preimage of \(x_\alpha(s)\) commutes
  with the preimage of \(x_\alpha(t)\).
- `liftCommutator_diag`: for every root, combining both cases with
  `exists_b2_partner`.

## Relation (B) (step (8))

- `liftX_commutator_step`: fix a height \(\theta\) positive on
  \(\gamma\ne\delta\). Assume (B) for \(X\) for all distinct pairs of roots of
  positive height whose heights sum to more than
  \(\theta(\gamma)+\theta(\delta)\). Then (B) holds for \(\gamma,\delta\). Let
  \(T\) be the set of roots \(i\gamma+j\delta\) with \(i\ge1\), \(j\ge0\).
  It is closed of positive height. On \(T\), \(X\) satisfies (A) and the
  shape of (B): pairs of distinct roots of \(T\) have larger height sum, and
  equal roots are handled by `liftCommutator_diag`. By Lemma 36
  (`injOn_rootSpan` with the matrix projection composed with \(q\)), the
  map \(q\) is injective on the span of \(T\). Let \(\Pi(t)\) be the right
  side of (B) for \(X\). Since (B) holds in \(G\), injectivity gives
  \(X_\gamma(t)\,\Pi(t')\,X_\gamma(t)^{-1}\,\Pi(t)=\Pi(t+t')\). Hence the
  defect \(F(t)=[X_\gamma(t),X_\delta(u)]\,\Pi(t)^{-1}\), which is central,
  is additive. Conjugation by a preimage of the separating torus element
  multiplies the parameter of each term \(i\gamma+j\delta\) by \(\mu^i\), so
  \(F(\mu t)=F(t)\) and \(F=1\).
- `liftX_commutator_of_ne`: (B) for all \(\delta\ne\pm\gamma\), by strong
  induction on \(2N-\theta(\gamma')-\theta(\delta')\). Here \(\theta\) is
  positive on \(\gamma\) and \(\delta\) (`exists_height_pos_pos`) and \(N\)
  bounds \(\theta\) on all roots.
- `exists_hom_comp_eq_toQuot`: with \(a_0^2\ne1\), the family \(X\)
  satisfies `SatisfiesSteinbergRelations`. For \(\beta=\alpha\), both sides of
  (B) are \(1\). Evaluation gives `f : StGroup D k →* E`, and
  `SteinbergGroup.hom_ext` shows `q.comp f = toQuot D`.

## Relation to the source

The argument follows Steinberg's steps (1)–(8). The base of the extension
is the torus-defect quotient. The final theorem transfers to \(G(k)\) through
the presentation theorem. There are two differences. The long roots of type
\(C_n\) in step (6b) are handled by the \(B_2\) lemma `b2_x_mem` instead of
the structure constants of Lemma 33. The induction of step (8) runs over
heights, and its additivity step uses the injectivity of Lemma 36 in place
of the explicit commutator calculus.

## Sources

- Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups`; PDF page = printed page plus 13.
  Chapter 7, proof of Theorem 10, steps (1)–(8), printed pp. 50–51 (PDF
  pp. 63–64); Chapter 6, Lemma 36, printed p. 43 (PDF p. 56).
