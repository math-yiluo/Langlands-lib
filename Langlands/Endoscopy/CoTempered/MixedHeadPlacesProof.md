# Restriction and the two parts of an endoscopic split

`mixedHeadPlaces` proves `MixedHeadPlacesStatement` for a finite family $S$ of
added blocks. It gives the calculation on component representatives used for
the mixed block and its diagonal restriction in the proof of AGIKMS Lemma 7.6.1.
The calculation takes place before twisting either endoscopic factor.

## Placing the occurrences

Write $B$ for the multiset of values of $S$ and assume that the blocks of $Y$
are those of $X$ plus $B$. Filter this equality by the good-type test of $Y$.
The tests agree at the two groups, so `Restores.filter_good` recovers the good
occurrences of both parameters. Every added block passes the filter. Thus
`map_univ_sum` identifies the enumeration on $X.I \oplus J$ with the same
multiset as the enumeration on $Y.I$. The lemma `exists_equiv_of_map_univ_eq`
provides a bijection preserving each label. It matches occurrences even when
an added block has the same label as an old one.

## Laws for every placement

Take any placement $P$ with its label-preserving bijection `P.idx` and total
multiset equality. The laws use these data alone, independently of how $P$ was
obtained. Injectivity and disjointness of the summands show that restriction
sends each old basis vector to its original basis vector and each new one to
zero. Reindexing the sum for $s_Y$ by `P.idx` gives exactly the sum of the
new basis vectors when the old Arthur lengths are one and the new lengths are
even.

Now let $s$ have common coordinate $a$ on the added occurrences and put
$t=P.\mathrm{erase}(s)$. In the determinant sum, reindex by `P.idx` and factor
$a$ out of the new terms. With whole block dimensions and arithmetic modulo two,
this gives
$$
\det_Y(s)=\det_X(t)+a\sum_{j\in J}\dim(S_j)=\det_X(t)+a\dim(B).
$$

For the negative part, `enumerate` writes the filtered multiset as a sum of
singletons. After the same reindexing, the old sum is $X^-(t)$, and the new
sum is zero if $a=0$ and $B$ otherwise. For either parameter, `split_total`
partitions its good occurrences by zero and nonzero coordinates and includes
both halves of the other-type summands in the positive part. The two parts
therefore add to the full multiset. Cancelling $Y^-(s)$ in the total equality
gives $Y^+(s)=X^+(t)+B$ if $a=0$ and $Y^+(s)=X^+(t)$ otherwise. This step
requires no separate identification of the two parameters' other-type lists.

The conventions and application are in Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, §§1.5–1.6 and §7.6, proof of Lemma 7.6.1 (`agikms-2410-13504-v3`,
`2410.13504.tex`, lines 1398–1415, 1501–1515 and 9889–9909, SHA-256
`079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`).
