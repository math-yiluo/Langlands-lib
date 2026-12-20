# Signed cycles for groups of varying widths

`Langlands.Endoscopy.Tempered.blockRegrouping` proves
[`BlockRegroupingStatement`](BlockRegroupingStatement.md). One choice of
cycle coordinates works for the fixed labels and for every family of groups.
The proof extends the finite permutation calculation in
[`signedCycles`](SignedCyclesProof.md) by keeping track of the width of
each group element.

## Choice of cycles and widths

Apply `signedCycles` once to the permutation $\sigma$ and signs $\epsilon$.
It gives coordinates $C$ and a positive period $\ell$. Write $p(j,k)$ for
`C.pos` at $(j,k)$, $c_{jk}$ for `C.change` and $t_j$ for `C.sign`.
The positions enumerate all occurrences, with $\sigma$ advancing $k$ by
`finRotate` on the $m_j+1$ positions of cycle $j$. We have $c_{j0}=0$ and
$t_j=\sum_k\epsilon_{p(j,k)}$.

Set $n_j=d_{p(j,0)}$. The widths, lifted to the label universe by `ULift`,
are fixed labels for the identity involution since $d_{\sigma i}=d_i$.
The fixed-label conclusion of `signedCycles` gives $d_{p(j,k)}=n_j$ for
every $k$. Its parity formula applied to $d$ reduced modulo two gives
$$
\sum_i \epsilon_i d_i = \sum_j t_j n_j \quad\text{in }\mathbb Z/2.
$$
For any involution $D$ and any signed fixed tuple $b$, the same conclusion
on labels gives $D^{c_{jk}}b_{p(j,k)}=b_{p(j,0)}$ and, if $t_j\ne 0$,
$D b_{p(j,0)}=b_{p(j,0)}$. These choices precede the introduction of the
groups. They also cover fixed points of $\sigma$ and the empty index set.

## Transport of the action

For the family $H_r$ with involutions $\theta_r$, form the disjoint union
$X=\sum_{r:\mathbb N}H_r$ and its involution $F(r,x)=(r,\theta_r x)$.
`tag` sends a tuple $x$ to the function $i\mapsto(d_i,x_i)$ with values in
$X$. This map is injective since at each $i$ the two tags being compared
have the same first component. For $h:r=s$, write $h_*x$ for transport of
$x\in H_r$ to $H_s$. Eliminating $h$ proves `tagged_cast`,
$$
(s,\theta_s^e(h_*x))=F^e(r,x).
$$
Here exponent zero means the identity and exponent one means the given
involution. With $h$ the width equality at $i$, this proves
$\operatorname{tag}(Tx)=w(\operatorname{tag}(x))$ for the block action
$T$ and the signed action $w$ on $X$-valued functions. Iterating and using
$w^\ell=1$ from `signedCycles` gives $T^\ell=1$ by injectivity.

The isomorphism `chart` first reindexes along $p$, then applies the
continuous group isomorphism `coordinate` at each position and finally
curries the resulting tuple into a product indexed by cycles. Thus for
$h_{jk}:d_{p(j,k)}=n_j$ its value is
$$
\alpha(x)_{jk}=\theta_{n_j}^{c_{jk}}((h_{jk})_*x_{p(j,k)}).
$$
Reindexing and the coordinate changes are homeomorphisms. Currying and its
inverse are continuous because each output coordinate is an evaluation.
Multiplicativity follows at each position from that of `coordinate`.

By `tagged_cast`, the pair $(n_j,\alpha(x)_{jk})$ is exactly the value of
`C.read` on the tagged tuple. Apply the rotation identity of `signedCycles`
to that tuple and use injectivity of pairing with $n_j$. For $k<m_j$ we
get $\alpha(Tx)_{jk}=\alpha(x)_{j,k+1}$. At $k=m_j$ we get
$\alpha(Tx)_{j,m_j}=\theta_{n_j}^{t_j}(\alpha(x)_{j,0})$, including when
$m_j=0$.

## Product Haar measures

Fix any Haar measure $\mu_r$ for each width. The second countable locally
compact Hausdorff and Borel hypotheses give regularity and sigma-finiteness.
`measurePreserving_chart` follows the three maps defining $\alpha$.

1. The inverse of `MeasurableEquiv.piCongrLeft` reindexes the measures by
   $p$, by `measurePreserving_piCongrLeft`.
2. After identifying equal widths, each coordinate map is the identity or
   $\theta_r$. The latter preserves $\mu_r$ by
   [`RankinSelberg.measurePreserving_involutive_automorphism`](../../Representation/RankinSelberg/RankOneMatrixFunctionalEquationComparisonReflectedHaar.md),
   since the positive Haar modulus has square one. `measurePreserving_pi`
   combines these identities over all positions.
3. `measurePreserving_curry` tests the inverse map on measurable rectangles
   using `Measure.pi_eq`. The preimage of $\prod_{(j,k)}S_{jk}$ under
   uncurrying is $\prod_j(\prod_k S_{jk})$. Two applications of
   `Measure.pi_pi` and the product formula `Fintype.prod_sigma` give it
   measure $\prod_{(j,k)}\mu_{n_j}(S_{jk})$.

Composition gives the exact pushforward
$\alpha_*(\bigotimes_i\mu_{d_i})=\bigotimes_j(\bigotimes_k\mu_{n_j})$.

## Subgroup axes and characters

Suppose $\theta_r$ preserves $(N_r,\chi_r)$ as in
[`PreservesCharacter`](GLCycleWhittakerStatement.md). If a changed
coordinate belongs to its subgroup then so did the original coordinate,
and the character values are equal. In `coordinate_character` the identity
case is immediate. The flip case uses $\theta_r^{-1}(N_r)=N_r$ for
membership and the character equality in `PreservesCharacter` for the value.

For $u\in N_{n_j}^{m_j+1}$, insert $u$ on cycle $j$ and the identity on
every other cycle with `Pi.mulSingle`. Apply $\alpha^{-1}$ to this tuple.
The preceding coordinate fact and surjectivity of $p$ put every component
in $N_{d_i}$. Restricting the codomain of this composite homomorphism gives
`axis`, whose image under $\alpha$ is the prescribed single cycle.

Finally, reindex $\prod_i\chi_{d_i}(\operatorname{axis}(u)_i)$ by $p$ and
split the product over the cycles and their positions. Each factor equals
the character value on the corresponding inserted entry. All cycles other
than $j$ contribute one, leaving $\prod_k\chi_{n_j}(u_k)$, precisely
`cycleCharacter` evaluated at $u$.
