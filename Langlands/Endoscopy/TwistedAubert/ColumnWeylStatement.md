# Weyl flags for an ordered cuspidal induction

`Langlands.Endoscopy.TwistedAubert.ColumnWeylStatement` states a geometric
comparison used to obtain the twisted Euler sign. Its model is the proof of
AGIKMS, arXiv:2410.13504v3, Lemma 4.1.4, §4.3, pp. 84–88.

Let $Y$ be a complex for $\mathrm{GL}_n(E)$ with $n>0$, over a $p$-adic
field $E$. Its underlying representation is identified by `L : Y.Columns`
with the ordered normalized induction of a list of supercuspidals. The twist
is the pinned inverse transpose combined with a continuous field involution
$c$, possibly trivial. The additive character is nontrivial and invariant
under $c$. The twisting operator fixes a nonzero Whittaker functional for
that character.

As on p. 84, $r$ pairs occupy corresponding positions counted from opposite
ends of the list. The remaining columns are fixed and their cuspidal data
are pairwise distinct. For every column, the representation at its partner
is equivalent, after identifying ranks, to its pullback by the pinned twist
of the appropriate rank. This is the representation-theoretic form of the
conjugate-dual condition used here. The two positions of a pair can carry
isomorphic representations.

The conclusion is `Nonempty (L.WeylData r)`. This allows a choice of orbit
coordinates with this pair count. For every reflection-stable cut there is
a paired flag on the induced Jacquet term indexed by minimal double-coset
representatives. Split columns give zero pieces. Each fixed whole cell has
common twisted factors with the original induction. This formulation asks
for the flags and matching of factors that suffice for `GLComplex.weyl_sign`.
It is a derived formulation of the comparison used in the trace calculation.
This file states it without proof.
