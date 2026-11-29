# Centrality of the rank-one Steinberg projection

## Statement

The proposition `SteinbergRankOneCentralityStatement` in
`Langlands.Covering.BrylinskiDeligne` quantifies, at universe levels `u` and
`v`, over every field \(F\), of any characteristic and cardinality, and over
every type \(\iota\) of root
indices with presentation data `D : SteinbergPresentationData ι`. It takes two
hypotheses.

- The rank branch is one, `D.rank = .one`. Then `SteinbergGroup F D` is
  presented by root additivity (A) and the rank-one relation (B′),
  \(w_\alpha(a)x_\alpha(u)w_\alpha(-a)=x_{-\alpha}(-a^{-2}u)\) for
  \(a\in F^\times\) and \(u\in F\).
- Some index \(\alpha\) satisfies \(-\alpha\ne\alpha\), and every index equals
  \(\alpha\) or \(-\alpha\). Here \(-\alpha\) is `D.opposite α`. So the
  indices are exactly one root and its distinct opposite.

The conclusion is that the kernel of `SteinbergGroup.toTorusDefectQuotient D`
lies in `Subgroup.center (SteinbergGroup F D)`. That map is the projection
from the presentation by (A) and (B′) onto `TorusDefectQuotient F D`, which
also imposes torus multiplicativity (C),
\(h_\alpha(a)h_\alpha(b)=h_\alpha(ab)\) for every root index and all
\(a,b\in F^\times\). The module
`Langlands.Covering.BrylinskiDeligne.SteinbergPresentation` defines both
presentations and the projection. Its lemma
`SteinbergGroup.ker_toTorusDefectQuotient` identifies the kernel as the normal
closure of the torus defects
\(d_\alpha(a,b)=h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\).

The field `commutatorTerms` of `D` appears only in the relations of the
higher-rank branch, so it does not enter this statement. This file states the
proposition and does not prove it.

## Source

Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
`steinberg-2016-lectures-chevalley-groups`, PDF SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
In the chapters cited here, the PDF page is the printed page plus 13.

- Chapter 7, the definition of a central extension and Example (a), printed
  p. 47, PDF p. 60. A central extension of \(G\) is a surjection
  \(\pi:G'\to G\) with \(\ker\pi\subseteq Z(G')\). Example (a) is the map
  \(\pi:G'\to G\) of Chapter 6.
- Chapter 6, Theorem 8 and the definitions before Lemma 36, printed p. 43,
  PDF p. 56. When \(\operatorname{rank}\Sigma=1\), \(G'\) is presented by
  (A) and (B′), and \(\pi\) sends \(x'_\alpha(t)\) to \(x_\alpha(t)\) in the
  universal Chevalley group \(G\).
- Chapter 6, proof of Theorem 8(b), printed p. 45, PDF p. 58. It defines
  \(G''\) by adding (C) and proves that \(\pi'':G''\to G\) is an isomorphism.
- Chapter 6, Lemma 37(a) and (d), printed p. 44, PDF p. 57. These derive
  \(h'_\alpha(t)x'_\beta(u)h'_\alpha(t)^{-1}=x'_\beta(t^{\langle\beta,\alpha\rangle}u)\)
  from (A) and (B′) in rank one.

## Relation to the source

A rank-one root system \(\Sigma\) consists of one root \(\alpha\) and its
opposite \(-\alpha\ne\alpha\). The second hypothesis expresses this on the
indices of `D`. Steinberg's \(\pi\) goes to the universal Chevalley group
\(G\). Here the target is `TorusDefectQuotient F D`, which is the abstract
presentation of \(G''\), so no model of \(G\) is needed. The map \(\pi\) is the
composite of the projection \(G'\to G''\) with \(\pi''\), which is an
isomorphism by Theorem 8(b). So both maps have the same kernel. Example (a)
therefore gives this statement for root data of rank one.

The statement also follows from (A) and (B′) alone. By Lemma 37(d),
\(h'_\alpha(t)\) acts on each generator \(x'_\beta(u)\) by the character
\(t\mapsto t^{\langle\beta,\alpha\rangle}\) of \(F^\times\). Each defect
\(d_\alpha(a,b)\) therefore commutes with every generator, so the normal
closure of the defects is central. This argument applies over every field.
