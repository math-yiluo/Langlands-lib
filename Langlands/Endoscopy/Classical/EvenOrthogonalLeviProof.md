# Proof of the flag stabilizers and Levi products for p-adic quasi-split SO(2m+2)

The theorem `EvenOrthogonal.MatrixModel.leviHypothesesStatement` proves
`LeviHypothesesStatement` of
`Langlands.Endoscopy.Classical.EvenOrthogonalLeviStatement`: the matrix model
`MatrixModel.points m d` is the special orthogonal group `special m d` of the
rational model written in the coordinates `coord m`; the parabolic $P$ and the
Levi $M$ of `standardParabolic F s` are the flag stabilizers `s.connectedP` and
`s.connectedM`; and $M$ is the Levi product given by `Cuts.blockAction` or
`Cuts.wingAction`. The theorems `comparisonStatement`,
`blockLeviProductStatement` and `wingLeviProductStatement` prove the three
parts. Most of the work happens over an arbitrary field $F$ in which $2\ne0$
(namespace `Comparison`); the p-adic field enters only at the end.

## The comparison isomorphism

`coordEquiv m` is `coord m` as a bijection `Index m ≃ Coord m`; it is injective
by a case check on `EvenOrthogonal.position`, and both sides have $2m+2$
elements. `gramUnit_coord` and `gramUnit_eq` show that `gramUnit m d` is the
Gram matrix `EvenOrthogonal.gram m d` of the rational form, reindexed along
`coordEquiv m`. An isometry $g$ preserves the Gram matrix
(`gram_preserved`: $M_g^{\mathsf T}\,\mathrm{gram}\,M_g=\mathrm{gram}$ for
$M_g=$ `matrix g`), and conversely an invertible matrix preserving the Gram
matrix is the matrix of an isometry (`realize`), because
$v^{\mathsf T}\,\mathrm{gram}\,w$ is the form (`gram_eval`).

`rep m d` sends an isometry to its matrix, reindexed along `coordEquiv m`, as
a homomorphism into $\mathrm{GL}_{2m+2}(F)$. It is injective, its entry at
`(coord m i, coord m j)` is `matrix g i j` (`rep_apply`), and its determinant
is `det m d g` (`det_rep`). Hence `rep` maps `special m d` into `points m d`,
whose defining conditions are the preservation of `gramUnit m d` and
determinant one (`rep_mem_points`), and every element of `points m d` comes
from `special m d` (`exists_rep_eq`, by `realize` and the determinant).
`specialEquiv m d` is the resulting group isomorphism
`special m d ≃* points m d`.

## Upper and lower conditions as flag conditions

The subgroups $P$ and $M$ of `standardParabolic F s` are the elements $x$ of
`points m d` whose matrix `inBasis s x` $=$ `(basis s)⁻¹ * x * basis s`
in the coordinates `basis s` is block upper triangular, respectively block
diagonal, for the labels `SplitBC.cutLabel .sp (cells s)`.

In the coordinates `basis s` the form has the monomial Gram matrix
`flagGram s = monomial (flagPerm s) (flagCoeff s)`
(`transportedGram_basis`, `flagGram_eq`), and the conjugated group is the fixed
point group of the twisted inverse transpose (`isFormGroup_of`). For a monomial
matrix the twist has the explicit entries of `twist_monomial_apply`, so
`inBasis_apply` and `inBasis_inv_apply` express each entry of `inBasis s x`
by an entry of its inverse at the positions reflected by `flagPerm s`, up to
unit factors, and conversely. The permutation `flagPerm s` reverses the labels
(`flagPerm_label`).

For a pair of matrices $G,H$ related in this way, `isUpper_iff_flags` shows
that $G$ is block upper triangular exactly when both $G$ and $H$ map each
coordinate flag `SplitBC.flag .sp (m + 1) F k`, for $k$ in the cuts of
`cells s`, into itself: the entries below the diagonal blocks and left of
`c.last` vanish by the flag conditions of $G$, and the remaining ones are
reflected entries of $H$, which vanish by the flag conditions of $H$. The
same holds for block lower triangular matrices with the opposite coordinate
flags `oppFlag`, spanned by the last $k$ coordinate vectors
(`isLower_iff_flags`, via the reversal `isLower_iff_isUpper_rev`). Since a
subspace is mapped onto itself by $g$ exactly when $g$ and $g^{-1}$ map it
into itself (`map_eq_iff`), `isUpper_inBasis_iff` and `isLower_inBasis_iff`
state: for $x$ in `points m d`, `inBasis s x` is block upper (lower)
triangular if and only if it stabilizes the coordinate flags (opposite
coordinate flags) of the cuts of `cells s`. Block diagonal means both
(`isBlockDiagonal_iff`).

## Transport of the flag spaces

`transport m F` is the linear isomorphism from the rational space to the
coordinate space `Coord m → F` induced by `coordEquiv m`; it intertwines an
isometry $g$ with the matrix `rep m d g` (`toLin'_rep_comp`), so $g$ stabilizes
a subspace $W$ exactly when `rep m d g` stabilizes its image
(`map_transport_eq_iff`). It sends the rational flag spaces `flag m F k` and
`oppositeFlag m F k`, $k\le m$, to the coordinate flags `SplitBC.flag` and
`oppFlag` (`map_flag`, `map_oppositeFlag`), and the completions
`completion m r` and `oppositeCompletion m r` to the coordinate flag of
dimension $m$ plus the line through $r\,e_m+e_{m+1}$, respectively
$-r\,e_m+e_{m+1}$ (`map_completion`, `map_oppositeCompletion`).

Without a wing, `basis s` is the identity. With a wing $r$, `basis s` is the
wing basis `wingBasis m r`, which is the identity off the binary plane: it fixes
the coordinate flags and opposite flags of dimension at most $m$
(`wingMap_flag`, `wingMap_oppFlag`, from `wing_entry_eq_zero`). On the binary
plane it sends $e_m$ and $e_{m+1}$ to nonzero multiples of $r\,e_m+e_{m+1}$
and $-r\,e_m+e_{m+1}$ (`wingMap_single_mid`, `wingMap_single_mid'`), so it
carries the coordinate flag of dimension $m+1$ (`flag_succ_mid`) and the
opposite one (`oppFlag_succ_mid`) to the transported completions
(`wingMap_flag_succ`, `wingMap_oppFlag_succ`, using
`Submodule.span_singleton_smul_eq`). Together: the basis change `basis s`
carries each coordinate flag of `cells s` to the transport of the
corresponding space of $s$ (`flag_match`, `oppFlag_match`, `completion_match`,
`oppositeCompletion_match`); the cuts of `cells s` are those of $s$, with
$m+1$ added for a wing.

Combining this with conjugation (`map_conj_eq_iff`), `spaces_iff` and
`oppositeSpaces_iff` show: an isometry $g$ stabilizes all spaces of
`s.spaces` (of `s.oppositeSpaces`) if and only if `inBasis s (rep m d g)`
stabilizes the coordinate flags (opposite coordinate flags) of the cuts of
`cells s`.

## The parabolic and the Levi subgroup

For $g$ in `special m d`, `rep_mem_parabolic_iff` and `rep_mem_levi_iff`
chain these equivalences: `rep m d g` lies in the conjugated block upper
triangular group exactly when $g$ lies in `s.connectedP`, and in the
conjugated block diagonal group exactly when $g$ lies in `s.connectedM`.
Since `specialEquiv` is surjective, `standardParabolic_P` and
`standardParabolic_M` identify $P$ and $M$ with the images of `s.connectedP`
and `s.connectedM` under `specialEquiv m d`, which together with
`rep_apply` is `comparisonStatement`.

`leviEquiv F s` is the resulting isomorphism `s.connectedM ≃* M`; its value
at $g$ has entry `g (Pi.single j 1) i` at `(coord m i, coord m j)`
(`leviEquiv_apply`).

## The Levi products

The Library theorems `blockLevi` (module
`Langlands.Endoscopy.Classical.EvenOrthogonalBlockLevi`) and `wingLevi`
(module `Langlands.Endoscopy.Classical.EvenOrthogonalWingLeviProof`) prove
`BlockLeviStatement` and `WingLeviStatement` over every field of characteristic
zero. A p-adic field has characteristic zero, since $\mathbb Q_p$ embeds into it
(`charZero_of_injective_algebraMap`). Their first components give
isomorphisms `c.Blocks F × special (m - c.last) d ≃* s.connectedM` and
`c.finish.Blocks F ≃* s.connectedM` acting by `c.blockAction` and
`c.wingAction r`. Composing them with `leviEquiv F s` gives the isomorphisms
onto $M$, and `leviEquiv_apply` turns the vector formulas into the entry
formulas of `BlockLeviProductStatement` and `WingLeviProductStatement`.

## Dependencies

The proof uses the coordinate-flag lemmas `SplitBC.LeviBlocks.flag_map_le_iff`,
`SplitBC.LeviBlocks.apply_eq_zero_of_flags`,
`SplitBC.LeviBlocks.cutLabel_lt_of_end` and `SplitBC.LeviBlocks.cutLabel_nonneg`
of `Langlands.Endoscopy.Classical.SplitBCLeviProof`, which hold for the label
shapes of every family and rank and so apply to the coordinates `Coord m` of
the matrix model.
