# Proof of the twisted catalog criterion

`MixedAllCatalog.allCatalog` proves [AllCatalogStatement](MixedAllCatalog.md).
Fix a component label $s$ at the hatted key `P.y` and its image `T.move s` at
`P.x`. The theorem gives a separate implication for each ordered factor,
positive to positive and negative to negative. On either side the equality of
group indices and that side's `Input` suffice for [MixedAllCharts.Side](MixedAllCharts.md).
In particular, the parity is common **within** a side. The two sides may use
different twisting characters.

The model for this criterion is the smaller parameter in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, §7.6, case (c), pp. 132–133 and Lemma 7.6.2
on p. 135 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The hatted residual parameter has a tempered part and one summand
$\rho_1\boxtimes S_{2x}\boxtimes S_2$. The proof below derives the family
conditions for any split from the catalog and field models. It assumes the
matching to GL and the charts, and makes no assertion about the packet signs
of Lemma 7.6.2.

## Tensor models and the exceptional block

Write $A=\varphi\boxtimes S_n$ for the tensor formula `M.tensor b`, where
$n$ is the Arthur dimension of $b$. When $n=1$, `tempered_one` compares the
matrices at $(1,a)$ and $(1,1)$ entry by entry. The only entry of $S_1(a)$
is $1$, so the Arthur action is trivial.

For $n=2$ the required [Shape](MixedOperators.md) has an irreducible tempered
base. First, `bounded_first` fixes an Arthur index $r$ and uses

$$
 A((w,1),1)_{(i,r),(j,r)}=\varphi(w,1)_{i,j}.
$$

Extracting this submatrix is continuous. `boundedOnWeil_of_continuous`
uses the slice on both matrices and their inverses to transfer compactness
of the Weil image closure from $A$ to $\varphi$. Thus `shape_two` can inflate
$\varphi$ to an Arthur representative by ignoring the Arthur coordinate.
Inflation preserves algebraicity and gives trivial Arthur action. A subspace
invariant under the inflation is invariant at every $(g,1)$. By `M.simple`,
the matrices of $\varphi$ span the full matrix space, so that subspace is
zero or the whole space. Finally `trace_tensorFormula` and `trace_arthurHom_two`
give the required character identity

$$
 \operatorname{tr} A((w,d),a)=\operatorname{tr}\varphi(w,d)\operatorname{tr}a.
$$

## Common parity after the twist

The residual parameter has empty bad part by `P.pure'`. Each of its good
occurrences survives in the ambient presentation by `P.q.keeps`. The chosen
occurrence `T.new` is good there, `P.gl'` makes the inserted block constant,
and `P.q.selfDual` identifies its conjugate dual. Hence `M.good` gives every
ambient block the same parity $\varepsilon_0$, the sign of the group at `P.y`.

For a side with untwisted multiset $N$, `TwistAt` supplies a single continuous
conjugate-self-dual Weil character $\chi$ with relatively compact image.
Pull it back to $\eta$ by ignoring both special linear coordinates. For the
extended conjugation data $\Delta$, we still have
$\eta(\Delta.c(g))=\eta(g)^{-1}$. Thus `parityCharacterTwist` gives every
character twist the same parity $\varepsilon_0\eta(\Delta.d)$.

To pass to the actual catalog representatives, `parity_of_class` first takes
the dimension equality from the dependent pair in `TwistAt`. Equality of the
Arthur classes then supplies a matrix conjugating the catalog representative
to the character twist. `parityChangeBasis` pulls the parity back along that
matrix. With the given equality of lifts, `parity_list` obtains `R.Parity`
for all entries of the twisted side.

## Counting occurrences and assembling the two sides

For each block put $f(b)=\operatorname{arthurDim}(b)-1$. By `P.ambient'`,
`C.adim` and the shape equality `hline`, the sum of $f$ over all occurrences
at `P.y` is one. Both added GL occurrences and the tempered residual part
contribute zero. The distinguished residual occurrence contributes one.

The lemma `total` partitions the good indices according to $s(j)=0$ or
$s(j)\ne 0$, leaving both halves of the bad part on the positive side.
Thus `plus s` and `minus s` add to the whole multiset. Either choice of $N$
has sum at most one by nonnegativity. `B.twist_arthur` preserves $f$ under
the side's catalog twist. The equality of multisets in `Input.charts` gives
$\sum_j f(e(j))\le 1$ for the supplied listing, counting repeated entries
separately.

If every Arthur dimension is one, `family_shape` uses `tempered_one` at every
index, including vacuously for the empty listing. Otherwise pick an index $k$
with dimension different from one. Positivity and the singleton bound force
its dimension to be two. For $j\ne k$, the bound on the pair $\{j,k\}$ forces
$f(e(j))=0$. Hence `shape_two` applies at $k$ and all other entries are tempered.

Finally `side_of_le` uses the listed representatives `M.rep (e j)` themselves.
Their dimensions are products of two positive integers. By `B.degree` their
sum is the degree of the source key, which equals the target degree by the
hypothesis on group indices. Keeping the supplied `ToGL` and `Charted` proofs
completes `Side`. Applying this argument to each of the two submultisets proves
the conjunction.
