# Reading the conjugation action from the Tits matrix

`Langlands.Endoscopy.ClassicalTits.BC.acts_of_read` proves the action
formula for any lift whose defining matrix is the prescribed one. It uses
`SplitBCLeviProof` to read the blocks and `TitsSplitBCActionSigns` for the
column coefficients. No additional choice of representative is needed.

Write $N$ for the Tits matrix, $X$ for the source Levi element and $Y$ for
its conjugate. Since a lift carries the source Levi to the target Levi, the
surjectivity of the target `LeviBlocks.leviEquiv` expresses $Y$ as a block
family and a residual group element. It suffices to recover these coordinates.

Let column $i$ of $N$ have coefficient $s_i$ in row $r(i)$. The signed
inverse gives a left inverse to $r$ by `row_comp`, so the $(r(i),j)$ entry of
$YN=NX$ reads

$$Y_{r(i),r(j)}s_j=s_i X_{i,j}.$$

The two matrix products each contribute a single summand. The formulas for
`leading`, its paired reciprocal and the odd middle column show that every
$s_j$ is nonzero in characteristic zero.

For target positions $u,v$ of a block with zero sign, choose $i,j$ in the
corresponding initial source block with the same offsets. `initial_hit` gives
the required target rows and `coeff_block_straight` cancels the coefficients.
For nonzero sign choose the paired columns at the reversed offsets.
`opposite_hit` gives the initial target rows. The paired block of the source
Levi matrix is the inverse transpose in paired coordinates. Thus for source
block $A$ the entry equation and `coeff_block_reversed` give

$$Y_{r(i),r(j)}=(-1)^u (A^{-1})_{\operatorname{rev}(v),\operatorname{rev}(u)}(-1)^v.$$

The entry formula `Tempered.SplitBCSignedLift.twist_apply_apply` identifies
this with the pinned twist. The same module's cast identities implement the
order-preserving identification of equal-width blocks.

On the middle interval $r$ is the identity and `coeff_fixed_tail` supplies a
common nonzero scalar. Cancellation leaves the entries unchanged. Equality of
the last cuts identifies the two residual groups, so entrywise equality gives
precisely the cast required by `BC.Acts`.
