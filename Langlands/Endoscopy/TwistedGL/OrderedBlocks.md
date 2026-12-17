# Two orders of the weight spaces of a GL parameter

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§3.3 pp. 66–69 and the opening of §3.4 p. 69. The definitions in
`Langlands.Endoscopy.TwistedGL` extract the finite linear algebra of these
pages. They use consecutive matrix coordinates in bases adapted to the first
flag.

## Dimensions

For a standard block shape $B$, `Strings B` records the numerical data of
$\bigoplus_j \phi_j^{(i)}\boxtimes S_{d_j^{(i)}}$ for each outer block $i$.
The dimensions $r_j^{(i)}=\dim\phi_j^{(i)}$ and degrees $d_j^{(i)}$ are
positive, with $\sum_j d_j^{(i)}r_j^{(i)}=B_i$. An occurrence is a pair
$(j,k)$ with $0\le k<d_j^{(i)}$. Its `weight` is the doubled exponent
$d_j^{(i)}-1-2k$, corresponding to position $k+1$ on p. 67.

`support` takes the image of the occurrence set. `width i a` adds the
dimensions of **all** occurrences with doubled exponent $a$, including
repeated summands. The block $V^{(i)}(a/2)$ has precisely this dimension.
`levels` enumerates the support in decreasing order, by reversing the finite
increasing enumeration. The refinement `rows` uses these widths. Its positivity
proof uses a preimage of each support element, and its rank proof sums over
fibres and then over the positions of each summand. This accounts for the
omission of zero spaces on p. 67.

## Orders and Weyl elements

The first shape `first` flattens `rows` in outer index order. `label` returns
the two indices and `exponent` gives the doubled exponent. `secondOrder` sorts
by negative doubled exponent, with equal values kept in their initial order
by `Tuple.sort`. Within a row the exponents are distinct. Thus ties in the
second order are resolved by increasing outer index. `second` reorders the
sizes accordingly.

`reversal` reverses the level indices within each row. `w₁` moves these blocks
without permuting coordinates inside a moved block. This is the reversal used
for the Levi quotient. The Library's `blockPermutation secondOrder` sends first
coordinates to second coordinates. Its inverse `w₂` goes from $M_2$ to $M_1$,
as needed to return to the first order on p. 68.

The argument $σ$ of `outer` moves **source** block $j$ of the reversed shape
to position $σ(j)$. `Matches` requires that the resulting shape be $B$ and
that the source width at $-a$ in original row $\operatorname{rev}(σ^{-1}i)$
equal the width at $a$ in row $i$. This is the numerical compatibility used
for $w\in W(\theta(M),M)$. It does not express an isomorphism of inducing
representations. `thetaWeyl` conjugates by coordinate reversal, as inverse
transpose fixes permutation matrices and the antidiagonal acts by reversal
on the Weyl group. `wPrime` is $w_2^{-1}w\theta(w_2)$, the second formula
on p. 69. These are coordinate permutations. The signed matrix representatives
for the integrals use the separate Tits lift of `NormalizedIntertwining`.
