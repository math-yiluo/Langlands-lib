# The first reduction for a twisted Levi

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), pp. 1277–1280, Lemma 6.1.1(1), (2), (4),
Remark 6.1.3 and Fact 6.1.7(1) (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Let $S$ be a maximal torus of a twisted Levi $M$ in $G$, let $q:M\to A$
exhibit the abelianization, and put $C=R(S,G)\setminus R(S,M)$ over a
splitting field $K$ of $S$. The root sets and character lattices are those
of the base changes to $K$. The actions here use $\operatorname{Aut}_F K$
and negation, so in particular apply over a finite Galois splitting field.
`LeviRootPartitionStatement` supplies the stability and nonvanishing witness
`hC` for `CoverDatum.ofRootSet` and the partition for `CoverDatum.ofRoots`.

`leviOrbit` collects the elements of $C$ in the orbit of a given element
under $\Omega(S,M)$. `LeviOrbitReductionStatement` includes stability of
$C$ under the entire group, so these are full orbits. Their finite set
`leviOrbitSet` realizes $R_S$ in Lemma 6.1.1. In particular, distinct orbits
with equal character sums remain distinct indices, as required by Remark
6.1.3. This is the model at a fixed torus, before comparison between tori.

The statement gives a `CoverDatum` on $A$ with this index set and a signed
equivariant surjection from $C$. Admissibility includes freeness of the sign.
`IsLeviOrbitReduction` fixes the surjection to be the orbit projection and
imposes `CoverDatum.IsReduction` for the actual map $f:S\to A$ induced by
$q$. Its equation (5.5.1) reads

$$
  f_K^* D(O)=\sum_{\alpha\in C,\ \pi(\alpha)=O}\alpha.
$$

Thus the labels are integral characters on the abelian quotient, with
equivariance built into the datum. The orbit sum is Weyl invariant, so the
character identification in `LeviInvariantCharactersStatement` explains why
such labels exist and are unique.

For every compatible pair of simple systems, the orbit gauge pulls back
to positivity for the ambient base. This formulates the descent of signs
in Lemma 6.1.1(4) with the convention of `basePositive`. The final
`IsGaugePartition` clause spells out its consequence for the disjoint union.
The partition preserves character labels, and the compatible bases agree on
Levi roots by `LeviCompatibleBaseStatement`. No invariance of a choice of
base under the Galois group is assumed. The statement concerns the geometric
input to the cover lift in Fact 6.1.7(1).
