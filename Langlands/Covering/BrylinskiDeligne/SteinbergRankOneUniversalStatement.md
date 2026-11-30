# Universality of the rank-one Steinberg projection

## Statement

The proposition `SteinbergRankOneUniversalStatement` in
`Langlands.Covering.BrylinskiDeligne` has the universe parameters `w`, `u`
and `v`. It quantifies over every field \(F\) in `Type u` and over every type
\(\iota\) of root indices in `Type v` with presentation data
`D : SteinbergPresentationData ι`. It takes three hypotheses.

- The rank branch is one, `D.rank = .one`. Then `SteinbergGroup F D` is
  presented by root additivity (A) and the rank-one relation (B′),
  \(w_\alpha(a)x_\alpha(u)w_\alpha(-a)=x_{-\alpha}(-a^{-2}u)\) for
  \(a\in F^\times\) and \(u\in F\).
- Some index \(\alpha\) satisfies \(-\alpha\ne\alpha\), and every index equals
  \(\alpha\) or \(-\alpha\). Here \(-\alpha\) is `D.opposite α`. So the
  indices are exactly one root and its distinct opposite.
- `Infinite F ∨ (4 < Nat.card F ∧ Nat.card F ≠ 9)`. For a finite field,
  `Nat.card F` is its number of elements. On an infinite type `Nat.card`
  takes the value \(0\), so infinite fields form a separate case. The field is
  therefore infinite, or finite with \(|F|>4\) and \(|F|\ne 9\). Since the
  order of a finite field is a prime power, the excluded finite fields are
  those with 2, 3, 4 and 9 elements.

The conclusion is
`IsUniversalCentralExtension.{w} (SteinbergGroup.toTorusDefectQuotient D)`.
The map `SteinbergGroup.toTorusDefectQuotient D` is the projection from the
presentation by (A) and (B′) onto `TorusDefectQuotient F D`, which also
imposes torus multiplicativity (C),
\(h_\alpha(a)h_\alpha(b)=h_\alpha(ab)\) for every root index and all
\(a,b\in F^\times\). The module
`Langlands.Covering.BrylinskiDeligne.SteinbergPresentation` defines both
presentations and the projection.

By the definition in `Langlands.GroupTheory.UniversalCentralExtension`, the
conclusion has two parts. The projection is surjective and its kernel lies
in the center of `SteinbergGroup F D`. Moreover, for every group
`H : Type w` and every central extension projection
`q : H →* TorusDefectQuotient F D`, exactly one homomorphism
`f : SteinbergGroup F D →* H` satisfies
`q.comp f = SteinbergGroup.toTorusDefectQuotient D`. The universe `w` of
the competing middle groups is a parameter of the statement, independent of
the universe `max v u` of `SteinbergGroup F D`. So a proof of the statement
gives universality among the central extensions whose middle groups lie in
any one universe.

The field `commutatorTerms` of `D` appears only in the relations of the
higher-rank branch, so it does not enter this statement. This file states the
proposition and does not prove it.

## Source

Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
`steinberg-2016-lectures-chevalley-groups`, PDF SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
In the chapters cited here, the PDF page is the printed page plus 13.

- Chapter 7, printed p. 47, PDF p. 60: the definitions of a central extension
  and of a universal central extension.
- Chapter 7, Theorem 10, printed p. 49, PDF p. 62. Let \(\Sigma\) be an
  indecomposable root system and \(k\) a field with \(|k|>4\) and, if
  \(\operatorname{rank}\Sigma=1\), \(|k|\ne 9\). Let \(G\) be the universal
  Chevalley group, abstractly defined by the relations (A), (B), (B′), (C) of
  Chapter 6. Let \(G'\) be the group defined by (A), (B), (B′), with (B′) used
  only in rank one, and \(\pi:G'\to G\) the natural homomorphism. Then
  \((\pi,G')\) is a universal central extension of \(G\). The remark after
  the theorem, printed pp. 49–50, names \(\mathrm{SL}_2(4)\) and
  \(\mathrm{SL}_2(9)\) as exceptions when the restrictions on \(k\) are
  omitted. The proof is on printed pp. 50–51, PDF pp. 63–64. Its step (6c)
  treats the rank-one case.
- Chapter 6, the relations and Theorem 8, printed p. 43, PDF p. 56. In rank
  one, \(G'\) is presented by (A) and (B′).
- Chapter 6, proof of Theorem 8(b), printed p. 45, PDF p. 58. It defines
  \(G''\) by adding (C) to the relations of \(G'\) and proves, over every
  field, that \(\pi'':G''\to G\) is an isomorphism.

## Relation to the source

A rank-one root system \(\Sigma\) consists of one root \(\alpha\) and its
opposite \(-\alpha\ne\alpha\), and it is indecomposable. The second
hypothesis expresses this on the indices of `D`.

In rank one, Theorem 10 includes (B) among the relations of \(G'\). For
\(\alpha+\beta\ne 0\) this forces \(\beta=\alpha\). No positive combination
\(i\alpha+j\alpha\) is a root, so (B) asserts only that
\(x_\alpha(t)\) and \(x_\alpha(u)\) commute. This follows from (A), and
Chapter 6 presents \(G'\) in rank one by (A) and (B′) alone, as
`SteinbergGroup F D` does.

The target of Steinberg's \(\pi\) is the universal Chevalley group \(G\).
Here the target is `TorusDefectQuotient F D`, the abstract presentation of
\(G''\), so no model of \(G\) is needed. The map \(\pi\) is the composite of
the projection \(G'\to G''\) with \(\pi''\), which is an isomorphism by
Theorem 8(b). Composing with an isomorphism of the base groups gives a
bijection between the central extensions of \(G''\) and those of \(G\), and
this bijection respects homomorphisms over the base. Therefore
\((\pi,G')\) is a universal central extension of \(G\) exactly when the
projection \(G'\to G''\) is a universal central extension of \(G''\). In rank
one, Theorem 10 therefore gives this statement.

An infinite field satisfies Steinberg's conditions \(|k|>4\) and
\(|k|\ne 9\). The third hypothesis states the conditions in this form
because `Nat.card` does not measure infinite types.
