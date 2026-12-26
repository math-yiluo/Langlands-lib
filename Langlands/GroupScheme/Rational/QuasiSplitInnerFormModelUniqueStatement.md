# Uniqueness of the quasi-split inner form over a field

`Langlands.GroupScheme.QuasiSplitInnerFormModelUniqueStatement` is a proposition definition
(a `def` returning `Prop`). This module states it and does not prove it.

## The statement

Let `k` be a field and `G`, `G'` group schemes over `k` with `IsConnectedReductive G` and an
isomorphism `G ≅ G'`. Let `q : QuasiSplitInnerForm G` and `q' : QuasiSplitInnerForm G'` be
presentations of `G` and `G'` as inner twists of quasi-split groups. Then the quasi-split
models are isomorphic: `Nonempty (q.model ≅ q'.model)`.

`QuasiSplitInnerForm G` (module `Langlands.GroupScheme.Rational.QuasiSplitInnerForm`) consists
of a quasi-split group `q.model` over `k` and an isomorphism `q.model ≅ G` over a finite Galois
extension whose discrepancy is a cocycle with values in the adjoint group of `q.model`. The
universe of `k` is the universe parameter `u` of the statement.

The case `G' = G` says that any two quasi-split inner forms of `G` are isomorphic. The
statement allows an isomorphism `G ≅ G'` so that it can be applied directly to groups that are
only known to be isomorphic, such as the neutral components of two twisted centralizers.

## Source

B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*, Panoramas et
Synthèses 42–43 (2014), Proposition 7.2.12, printed p. 258: over a semi-local base scheme `S`,
every reductive `S`-group admits a unique quasi-split inner form up to isomorphism. The
statement here is the case `S = Spec k`.

## Why it is true

Transport `q'` along the isomorphism `G ≅ G'`: composing the local isomorphism
`q'.model ≅ G'` with `G' ≅ G` presents `G` as an inner twist of `q'.model`, and the
discrepancy cocycle is unchanged. So `q.model` and `q'.model` are both quasi-split inner forms
of `G`, hence inner forms of each other, and Conrad's uniqueness gives `q.model ≅ q'.model`.
Conrad's proof twists a Borel pair of one model by the class relating them; over a field the
obstruction lies in the Picard group of a finite étale algebra, which is trivial.
