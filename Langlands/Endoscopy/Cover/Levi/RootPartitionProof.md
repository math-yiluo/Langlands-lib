# The common torus and the two sets of roots

`Langlands.Endoscopy.Cover.leviRootPartition` proves
[`LeviRootPartitionStatement`](RootPartition.md). For a twisted Levi inclusion
$i:M\to G$ and a maximal torus $j:S\to M$, the composite $j\gg i$ is maximal
in $G$. Over any extension $K/F$ splitting $S$, the two inclusions of roots give
an equivalence

$$
R(S,M)\sqcup \bigl(R(S,G)\setminus R(S,M)\bigr)\simeq R(S,G)
$$

that preserves the characters in $X^*(S_K)$, the $\operatorname{Aut}(K/F)$
action and negation.

## Maximality over the ground field

`IsTwistedLevi.maximalTorus` chooses a field $E/F$ witnessing the factorization
$i_E=l\gg p$ through a parabolic $p:P\to G_E$. The groups $M$ and $G$ are
smooth and affine, and $j$ and $j\gg i$ are closed inclusions. Thus
`maximalTorusBaseChange` carries maximality of $j$ to $E$ and reduces
maximality of $j\gg i$ to the same field.

The rational Levi structure on $l$ supplies a unipotent radical $U\to P$
and a multiplication isomorphism $M_E\times U\to P$. By
`IsMaximalTorus.comp_of_radical_complement`, $j_E\gg l$ is maximal in $P$.
Since $G_E$ is connected reductive, `IsMaximalTorus.comp_parabolic` gives
maximality in $G_E$ after composition with $p$. Functoriality of base change
identifies this precise composite with $(j\gg i)_E$.

## Roots over the splitting field

Now use $K$ independently of $E$. Splitness of $S_K$ gives finiteness of
both sets of roots by `roots_baseChange_finite`, so `mem_rootFinset` reduces
the inclusion to one of Lie algebra weights. The base change $i_K$ is still
a closed inclusion, hence a monomorphism over the base. Its differential is
injective and preserves each character weight for $S_K$. Applying
`roots_subset_comp` to $i_K$ and $j_K$ therefore gives the inclusion.

Both finite sets are stable under field automorphisms and negation and
exclude zero by `rootFinset_isGaloisRootSet`. The lemma `isGaloisRootSet_sdiff`
applies the inverse automorphism or a second negation to show that a root
outside the smaller set stays outside. The difference inherits exclusion of
zero from the ambient set.

`Equiv.Finset.union` takes the internal roots first and `leviComplement`
second. `Finset.union_sdiff_of_subset` identifies the union with the full
set. On each summand the equivalence keeps the underlying character. Both
`CoverDatum.ofRoots` and `CoverDatum.ofRootSet` use this character as the
label and restrict the same two actions. The action identities thus follow
by subtype extensionality and the label identities hold by definition.
This construction allows either summand to be empty.

## Scope

The difference is Kaletha's $R(S,G/M)$ before taking Weyl orbits, as in
*On L-embeddings and double covers of tori over local fields*, Amer. J. Math.
**148** (2026), §2 p. 1235, §6 and Lemma 6.1.1 pp. 1277–1278, and p. 1279
before Fact 6.1.7 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).
Taking $K=F_s$ gives the absolute Galois action used there. The algebraic
proof works over arbitrary fields and requires no Galois hypothesis on
$K/F$ or rationality of $P$ over $F$.
