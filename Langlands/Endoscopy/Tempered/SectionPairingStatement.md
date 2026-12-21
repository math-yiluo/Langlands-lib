# Recovering the paired extension from an action on sections

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §1.10 pp. 30–32 and the proof of Lemma 6.2.1
p. 104, uses multiplicativity of the paired normalized operators on
induced representations. The normalized operators themselves have a
composition law on translates in Proposition 1.7.2, p. 25.
`SectionPairingStatement` gives a converse to the passage from
multiplicative extensions to a group action on sections, with
that action supplied independently.

## Smooth sections

Let a finite group \(H\) act by \(T_h\) on the space of smooth
sections for a smooth coefficient representation \(\sigma\) of a
subgroup \(P\) of a locally compact nonarchimedean group. Suppose
there are coefficient automorphisms \(A_h\) and coefficient values
\(N_h(f)\) satisfying
\[
(T_h f)(1)=A_h N_h(f),\qquad
N_h(T_k f)= A_k N_{hk}(f).
\]
Here \(N_h\) models the normalized operator evaluated at the identity.
The \(A_h\) form a representation of \(H\). Each underlying operator
has a `FinitePairedAction` realization.

## Signed block presentations

For a `PacketTable` presentation with nonarchimedean ambient group,
fix an inducing class. Assume naturality and composition of normalized
operators on translates and an action of `p.Normalizer` agreeing with
the paired self-maps for all words. Then the paired extensions satisfy
`ExtensionMultiplicative`, and the extension for every word admits a
`FinitePairedAction` realization. The action hypothesis is exactly the
conclusion of `MultiplicativeActionStatement`. Using that implication
with the very extension law one wants to deduce here would be circular.

The signed presentation covers its prescribed classes of blocks. The
first assertion permits other finite groups and smooth inducing data.
Neither assertion deduces a group action on sections from an isolated
full character identity.
