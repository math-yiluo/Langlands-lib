# Jacquet modules of the factors after an adjacent block merge

Let \(B\) have \(m\) blocks of size \(r>0\). Merge blocks \(k\) and
\(k+1\), and let \(S_j\) be the refinement that recovers the original
blocks inside block \(j\) of the merged shape. The published `slotFamily`
takes the normalized product of the original factors over each \(S_j\).
Each \(S_j\) has one or two blocks, all of size \(r\).

`slot_subquotient_jacquet_subsingleton` shows that for any subquotient
of a slot product, its normalized Jacquet module along \(D\) is zero
if \(D\) has at least two blocks and \(D\ne S_j\). The block count of
\(D\) is at least that of \(S_j\). If all blocks of \(D\) had size
divisible by \(r\), positivity and equality of the total sizes would
force equal block counts and size \(r\) in every block. The proof uses
the resulting indivisible block with `uniformJacquetVanishing` and the
cuspidality of the inducing tensor from `glCuspidalTensor`.

At an unmerged slot, `singleBlockNormalizedJacquetEquiv` uses the Jacquet
quotient map, which is bijective with trivial modulus in the one-block
case. Composing its inverse with `singleBlockNormalizedInducedEquiv`
identifies the slot Jacquet module with its original tensor. The adjacent
transposition fixes the factor of each unmerged slot.

At the merged slot, `shape_family_transport` identifies its rank and
ordered factors with those of the adjacent two-block product. The two-block
theorem supplies a nonzero proper invariant subspace and the normalized
Jacquet formula for the quotient by such a subspace. The second transport
identifies the reversed two-block tensor with the restriction of
`swappedFactors` to that slot.

The two-block input is Zelevinsky (1980), Proposition 1.11(b), printed
p. 175, `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Original article](https://www.numdam.org/articles/10.24033/asens.1379/)
