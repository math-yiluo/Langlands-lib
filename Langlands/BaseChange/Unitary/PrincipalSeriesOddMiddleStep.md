# The middle reflection of a fixed factor of odd size

Let `C` be a similitude model, let `w` be a fixed index, and suppose `p.rev.val = p.val + 2`.
Write `m = p + 1`, let `c` be the conjugation on the factor field `B_w`, and let `P` be
an `UnramifiedFixedFieldParameter` for `B_w/L`. This module derives the spherical integral
of the reflection `s` swapping `p` and `p.rev` at `w` from the unitary matrix identities
in `PrincipalSeriesUnitaryThree` and the integration theorem in `PrincipalSeriesHeisenbergStep`.
It is the nonreduced rank-one case of the spherical intertwining calculation treated in
Casselman, *The unramified principal series of p-adic groups I. The spherical function*,
Compositio Math. 40 (1980), §3.

## Middle block and retraction

The lemmas `upperUnipotent_mul_entry_two` and `upperUnipotent_inv_entry_two` compute the
corner entry of a product and an inverse when the two indices have gap two. The product
formula retains the cross term through the unique intermediate index. The lemma
`swap_lt_swap_of_gap` identifies the three increasing pairs whose order changes under the
transposition.

The embedding `oddTriple` selects the coordinates `(p, m, p.rev)` and intertwines the two
index reversals. The group homomorphism `oddEmbedding` inserts a matrix of `unitaryThree c`
on this block at `w`. It is continuous and takes upper unipotent, lower unipotent, diagonal,
and integral matrices into `C.N`, `C.oppositeRadical`, `C.T`, and `C.K.subgroup`, respectively.
The Weyl element of the block maps to `C.middleRep w p` by `oddEmbedding_swap` and
`middleRep_element`.

For `u ∈ C.N`, let `a`, `b`, and `d` be its entries at `(p,m)`, `(p,p.rev)`, and `(m,p.rev)`
at `w`. The fixed-factor twist equation gives `d = -c(a)` and `b + c(b) = -a c(a)`.
The criterion `oddMid_entries_eq_zero_iff` then characterizes when `s⁻¹ u s ∈ C.N` by
`a = b = 0`. In one direction the three changed entries vanish. In the other direction
upper unipotence of the conjugate forces the adjacent and corner entries to vanish.

The map `oddCoordinate` extracts `(a, P.coord (b - a d β))`, where `β` is the integral
trace-one element of `P`. The equation for `b + c(b)` implies that `b - a d β` is skew,
so `P.heisElement` reconstructs the three entries. Applying `oddEmbedding` gives
`oddRetraction`. It is multiplicative on `C.N` by the adjacent and gap-two product
formulas. Its kernel on `C.N` consists of the elements with `s⁻¹ u s ∈ C.N`. To prove
it fixes `x` in the intertwining radical, apply this kernel criterion to
`x (oddRetraction x)⁻¹`. Its conjugate by `s⁻¹` belongs to both `C.N` and
`C.oppositeRadical`, so `x = oddRetraction x`.

## Chart, coroot, and spherical integral

The homeomorphism `oddParam` takes `(a,t)` to the image of `P.heisElement a t` in the
intertwining radical. Its inverse is `oddCoordinate`. The group law and the order bound
on the cocycle come from `P.heisElement_mul` and `P.ord_le_tau`, giving
`isChart_oddParam`. The level-zero criterion `oddParam_mem_K_iff` uses integrality of
the embedded block in one direction and the integral corner entry in the other.

The coroot `oddCoroot` is the embedded diagonal `diag(ι(x), 1, ι(x)⁻¹)`. Its
conjugation acts on `(a,t)` by `(ι(x)a,x²t)`. The middle reflection inverts the
coroot, and elements of order zero map into `C.K.subgroup`. On the shell from
level `m` to level `m + 1`, the corner has order `-(m + 1)`. The block Iwasawa
factorization with `y = ϖ_L ^ (m + 1)` gives `oddRep_inv_mul_oddHeisenberg`.

For `q = residueCardinality L` and `z = χ(oddCoroot(ϖ_L))` with `‖z‖ < 1`,
`hasSphericalIntegral_oddMiddleStep` applies the Heisenberg integration theorem to
obtain the scalar

$$
\frac{(1-q^{-2}z)(1+q^{-1}z)}{1-z^2}.
$$

The theorem takes the Iwasawa, opposite-normalizer, and half-modulus hypotheses of the
general integration theorem. `principalSeriesBorel_hasSphericalIntegral_oddMiddleStep`
supplies those hypotheses from `PrincipalSeriesMatrixModulus` when `2` is a unit
in the multiplier algebra. The `_abs` variants compute the integral for the absolute
value of `χ` with `‖z‖` in place of `z`.
