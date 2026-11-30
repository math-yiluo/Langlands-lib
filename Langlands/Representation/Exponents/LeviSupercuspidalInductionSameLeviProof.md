# The same-Levi corollary for represented supercuspidal induction

`leviSupercuspidalInductionSameLevi` proves
`LeviSupercuspidalInductionSameLeviStatement`. Normalized inductions of the
same irreducible supercuspidal representation from two parabolics with the
same Levi embedding have equal Jordan–Hölder factors with multiplicities
and a nonzero intertwiner. Each irreducible subquotient embeds in an
induction from some parabolic with the given Levi embedding and original
inducing representation.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, VI.5.4, Corollary and proof, printed p.175 /
PDF p.181. The registered source is
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

The proof applies `leviSupercuspidalSameLevi_of_association_embedding` to
the VI.5.4 theorem at carrier universes `v` and `max u v`, and to
`leviCuspidalEmbedding` at `max u v`. The equality of factors and the
intertwiner follow from association by the identity. For the embedding
assertion, VI.2.1 embeds the given subquotient into a supercuspidal
induction at `max u v`. The reduction lifts the original inducing carrier
and identifies the resulting induction with the original one. The common
constituent then gives association at `max u v`. Transport along its
conjugation yields an embedding for a parabolic with the original Levi
embedding and the original inducing carrier.
