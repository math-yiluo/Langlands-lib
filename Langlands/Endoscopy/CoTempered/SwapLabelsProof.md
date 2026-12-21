# Matching good occurrences after exchanging the two SL₂ factors

`swapLabels` proves [SwapLabelsStatement](SwapLabels.md). It recovers the
full multiset of blocks after the exchange, then matches the individual
occurrences of good blocks. Repeated labels and nonempty bad parts are
allowed.

The decomposition into good and paired summands comes from AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§1.5, p. 20. The Aubert dual parameter exchanges the Deligne and Arthur
arguments (§1.10, p. 29). The comparison with a tempered source in §6.3,
p. 107, motivates this calculation. The proof below uses only the stated
character and catalog hypotheses, with no temperedness assumption on the
source and no choice of component group isomorphism. The source is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Recovering multiplicities

Let $x$ be the given key and $y$ the key of $\phi$ on the same group,
where the swap of $\phi$ represents the class at $x$. Write $M_x,M_y$
for the two block multisets and $\chi_b$ for the character of block $b$.
By `ExchangesAt.trace`, the permutation $s$ satisfies
$\chi_{s(b)}(w,a,z)=\chi_b(w,z,a)$. Applying this equation twice gives
$\chi_{s^2(b)}=\chi_b$. Linear independence makes the character family
injective, so $s^2(b)=b$. At the identity, the traces are the dimensions,
so $\dim s(b)=\dim b$.

Choose representatives $\rho$ at $x$ and $\sigma$ at $y$ from the two
[`PacketTable.Presents`](../Classification/LocalPackets.md) hypotheses.
Equality of classes gives a matrix conjugating the swap of $\sigma$ to
$\rho$. Invariance of trace under this conjugation and the two trace
expansions give

$$
\sum_{b\in M_y}\chi_b(w,a,z)
=\operatorname{tr}\sigma(w,a,z)
=\operatorname{tr}\rho(w,z,a)
=\sum_{b\in M_x}\chi_{s(b)}(w,a,z).
$$

The lemma `recover` uses `Multiset.toFinsupp` to record natural-number
multiplicities. Induction on a multiset shows that the corresponding
linear combination of characters evaluates to the sum over its occurrences.
Restricting scalars from $\mathbb C$ to $\mathbb N$ preserves linear
independence. The displayed equality therefore identifies the two
multiplicity functions, giving $M_x.\mathrm{map}(s)=M_y$.

## Matching the good families

Injectivity of the table's group index identifies the two catalog groups.
For their common good-type predicate $p$, `ExchangesAt.good` and
involutivity give $p(s(b))\leftrightarrow p(b)$. Thus filtering commutes
with the permutation. In `select_good`, the `other` field of each
[decomposition](../ECR/Split.md) excludes both the bad multiset and its
conjugate dual, while `good` retains every indexed good occurrence.

The resulting equality of enumerated multisets lets
[`exists_equiv_of_map_univ_eq`](../Parameter/BlockConjugacy.md) match the
fibers over each label. It gives a bijection $e$ of good occurrences with
$b_y(e(j))=s(b_x(j))$. The family isomorphism relation is equality of
block labels, so injectivity of $s$ preserves and reflects it. The dimension
identity for $s$ gives equality of dimensions at matched occurrences.
