# Proof of the rational labelling of the surviving pairs

`Langlands.Endoscopy.Weighted.Unramified.survivingClassLabels` proves
[`SurvivingClassLabelsStatement`](SurvivingClassLabels.md). This is the passage in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, from the geometric pairs \((y,X)\) to rational representatives of
their Levi classes. The proof is a counting argument and uses no further input
from the source.

Write \(n\) for the number of surviving twists, \(\Xi_y\) for the pairs with
twist \(y\), \(\delta_k\) for the representatives `(P.sums r).δ k` and
\(M\) for `P.M`.

## Enumeration

`Finite.equivFin` gives an equivalence between the finite set of surviving
twists and `Fin n`. The rest of the proof fixes an arbitrary enumeration \(z\)
and sets \(\iota(i)=\{p\mid \mathrm{index}(p)=z(i)\}\). Every member \(q\) of
\(\Sigma_i\,\iota(i)\) has a surviving twist \(z(q_1)\). Since the surviving
type is nonempty and finite, `Nat.card_pos` gives \(0<n\).

## The transported descent family

The family on \(\Sigma_i\,\iota(i)\) has members \(\psi(p)\), index map
`Sigma.fst` and subgroups \(f(I_{z(i)})\) and \(f(N_{z(i)})\). The proof checks
the fields of `DescentFamily` from the geometric family as follows. The
equivalence between the two conjugation equations moves each condition between
the two sides.

* **`le`, `le_levi`.** The geometric inclusion \(j(N_y)\le j(I_y)\) gives
  \(N_y\le I_y\) by `Subgroup.map_le_map_iff_of_injective`, and hence
  \(f(N_y)\le f(I_y)\). Every image under \(f\) lies in `f.range`, which equals
  \(M\).
* **`normal`.** `SurvivingClassLabels.conj_mem_of_map` tests normality of
  \(j(N_y)\) in \(j(I_y)\) on the elements \(j(x)\) and \(j(g)\). Injectivity of
  \(j\) shows that \(N_y\) is closed under conjugation by \(I_y\).
  `SurvivingClassLabels.normal_map` pushes this closure forward to normality of
  \(f(N_y)\) in \(f(I_y)\).
* **`conj`.** Write an element of \(M\) as \(f(a)\). An \(M\)-conjugation from
  \(\psi(p)\) to \(\psi(q)\) is then a conjugation by \(j(a)\in j(R)\) on the
  geometric side. The geometric criterion gives equal twists and a conjugator
  \(j(b)\) with \(b\in I\), so \(f(b)\) conjugates on the rational side. Equal
  twists give equal indices because \(z\) is injective.
* **`separates`.** An \(f(N)\)-conjugation between members with the same index
  becomes a \(j(N)\)-conjugation between their geometric members. The geometric
  separation identifies the two pairs.
* **`covers`.** Let \(a\in I\). The geometric covering gives a pair \(q\) with
  the same twist and \(b\in N\) such that conjugation by \(j(b)\) after
  \(j(a)\) carries \(\phi(p)\) to \(\phi(q)\). `TwistedSpace.conj_mul` writes
  the two conjugations as conjugation by \(j(ab)\). The rational side then gives
  the same conclusion for \(f(b)\) after \(f(a)\).
* **`centralizer_le`.** An element \(f(a)\) of the centralizer of \(\psi(p)\)
  in \(M\) gives \(j(a)\) in the centralizer of \(\phi(p)\) in \(j(R)\). That
  element lies in \(j(I)\), so \(a\in I\) by injectivity of \(j\).

`Subgroup.relIndex_map_map_of_injective` gives
\([f(I_y):f(N_y)]=[I_y:N_y]=n\) for every surviving twist.

## Labels and the remaining fields

Every \(\psi(p)\) lies in the matching locus, so `covers` of the representative
set `(P.sums r).reps` gives \(k\) and \(g\in M\) with \(\delta_k\cdot g=\psi(p)\).
Here \(\cdot\) denotes the right conjugation `P.R.space.conj`. The proof
chooses these as `label` and `g`. The connected subgroups come from the
centralizer hypothesis, applied to the surviving twist \(z(q_1)\) of the pair.
The locus condition is the matching locus hypothesis.

For `misses`, suppose \(\delta_k\cdot h\) lies in the hyperspecial coset.
Since \(\delta_k\) lies in the matching locus, the realizations meet its class:
there are \(p\) and \(x\in M\) with \(\delta_k\cdot x=\psi(p)\). Then
\(\psi(p)\cdot(x^{-1}h)=\delta_k\cdot h\) lies in the coset, so the twist of
\(p\) survives. The pair \(p\) occurs in \(\iota(z^{-1}(\mathrm{index}(p)))\).
Its label is \(M\)-conjugate to \(\delta_k\), so it equals \(k\) by `separates`
of the representative set. Hence a label that is never attained has its whole
ambient class disjoint from the coset.

The returned subgroups and members agree with \(f(I_{z(i)})\),
\(f(N_{z(i)})\) and \(\psi(p)\) by definition.

## Fibre counts and finiteness

Fix a pair \(q_0\). Two pairs have the same label exactly when their members
are \(M\)-conjugate. One direction composes the conjugators `g`, the other is
`SurvivingClasses.label_eq`. So the fibre of `label` through \(q_0\) has the
cardinality of the \(M\)-conjugacy fibre of \(\psi(q_0)\).
`MatchingFibresCount.card_mul_relIndex`, applied to the transported family,
shows that this cardinality times `SurvivingClasses.index` at \(q_0\) equals
\([f(I):f(N)]=n\). For the label \(k\) of \(q_0\), `SurvivingClasses.index_eq`
identifies that index with the index \(m\) of `(P.sums r).connected k` in the
full centralizer of \(\delta_k\). This gives
\(\#\{q\mid \mathrm{label}(q)=k\}\cdot m=n\). Since \(m\neq0\) by
`finiteIndex`, `Nat.div_eq_of_eq_mul_left` gives the size \(n/m\).

The cardinal `Nat.card` of an infinite type is zero, and \(n>0\). Hence every
attained label fibre is finite by `Nat.finite_of_card_ne_zero`, and the other
fibres are empty. The representative type `P.Rep r` is finite, so
`Equiv.sigmaFiberEquiv` shows that \(\Sigma_i\,\iota(i)\) is finite. Each
\(\iota(i)\) embeds into it by `Sigma.mk`, so each \(\iota(i)\) is finite.
