# Matching Haar measures on corresponding cameral tori

`Langlands.Ngo.Nonstandard.cameralHaar` proves
[`CameralHaarStatement`](CameralCharacters.md). Each Haar measure on either
of the two cameral tori over the nonarchimedean local field $F$ determines
a unique partner. The comparison is local as in the paragraph before
Theorem 1.12.7 of [Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
p. 25, and Remark 17.7 of [Halleck-Dubé, *The weighted fundamental lemma
for non-split groups*](https://arxiv.org/abs/2611.26750v1), p. 173. Here the
tori $J$ and $K$ are supplied by the cameral data at $c$ and $h(c)$. The
comparison concerns their rational points with the canonical topology and
Borel measurable space. Affineness follows from `cameral_isAffine` on each side.

## The two characteristic conditions

Write $p$ for the residue characteristic of $F$. Good residue characteristic
over $k$ implies that $\operatorname{char} k$ is prime. Applying
`residueChar_of_fieldPoint` to $\operatorname{Spec} F\to S\to\operatorname{Spec} k$
gives $p=\operatorname{char} k$. Thus $p$ divides neither lattice index.
Also, [`pairedUnits`](PairedUnitsProof.md) makes the second index a unit in
$k$, as needed to compare changes of pointing.

By [`cameralCharacters`](CameralCharactersProof.md), there exists a pair $C$
of simultaneous charts and in **every** pair $E$ the actual Galois actions
intertwine under the rational pullback $\psi^*$. The proof applies
[`torusHaar`](TorusHaarProof.md) in each $E$ using this compatibility,
the two torus properties and the good prime just obtained. This gives the
unique partners and the representative test for `PairedHaar` in $E$.

## Passing from some charts to any charts

For arbitrary measures $\mu,\nu$, `CameralHaar` asks for some simultaneous
charts $E'$ in which `PairedHaar` holds. Fix $E$. The first pointings of
$E'$ and $E$ both lie over the same regular parameter $c$. Their second
pointings use the same respective frames and the images of the lifts under
$g$. Apply `chartAt_change` on $J$ and on $K$ to supply both character
transformation laws of [`haarPointing`](HaarPointingProof.md). Its
invariance result transfers the witness of matching from $E'$ to $E$.
Conversely, matching in $E$ supplies the required witness directly. This
proves the equivalence `inChart` for each $E$.

With $E=C$, `existsUnique_congr` transfers unique existence through this
equivalence, first with $\mu$ fixed and then with $\nu$ fixed. Finally,
take any $E$ with character maps $i,j$ and any morphism $a:J\to K$ such that
$$
  i^{-1}a^*j=n\psi^* \quad\text{on rational characters},\qquad (p,n)=1.
$$
Composing `inChart` with the representative test in $E$ gives exactly
[`MatchesHaar`](HaarTransport.md) for $a(F)$. Both measures must be Haar
and satisfy $\mu(U)=\nu(a(U))$ on some compact open subgroup $U$ carried
isomorphically onto an open subgroup. This test requires neither global
bijectivity on rational points nor a separate normalization of both maximal
compact subgroups.
