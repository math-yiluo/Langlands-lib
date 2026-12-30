# Degrees of the positive keys at zero and at the flip

`MixedAmbientFamily.hattedDegrees` proves `MixedAmbientFamily.HattedDegreesStatement`
from [MixedAmbientDegrees](MixedAmbientDegrees.md). For a hatted family `Y`, the positive
key at zero has degree $\sum_j Y.d(j)$. If the negative side at the flip is a singleton,
the positive key there has degree $\sum_{j < Y.m} Y.d(j)$, omitting the last GL member.

The motivating decomposition is in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §7.6, proof of Lemma 7.6.2, p. 135. There the negative factor of
$\widehat\psi'$ is $\phi_{\rm GL}$ and the positive factor still contains a copy of
$\phi_{\rm GL}$. The dimension count below follows from the Library definitions.
All auxiliary lemmas are in `MixedAmbientFamily.Degrees`.

## Two computations of the ambient degree

`dim_eq_of_constituents` compares two matrix representations with the same nonempty
multiset of Jordan–Hölder constituents. Both are continuous since `matrixConstituents`
returns the empty multiset in the discontinuous case. The multiplicities give identical
coefficients in the exact Grothendieck group. Evaluating `weilExactTrace_coefficients`
at the identity gives equal traces of identity matrices, hence equal dimensions.

`relevant_ambient` shows that every first coordinate of a replacement block is the GL
label or occurs in `c.X.φ₀`. Indeed, the shortened blocks and the mixed block use `C.ρ`,
which occurs at `C.d`, and the dual GL label equals the original one by `hg`.
For such a label $r$, `dim_of_basis` identifies the degree of an L-representation whose
Weil part has sole constituent `c.blocks.basis r` as `c.X.dim r`. It compares with
`c.blocks.gl` and uses `c.blocks.dimGL` in the GL case. Otherwise `MixedKeys.label_of_mem` supplies an
original index, and `WeilArthurBlock.singleton`, `c.blocks.weil` and `c.blocks.dim`
give the comparison at that index.

For each triple $(r,a,b)$ in the labelling of `Y`, the index equivalence in `SimConj`
identifies the member's dimension with the product of its Weil dimension and $ab$.
Summing with multiplicities gives `hatted_sum`. On the key side, `B.degree` and
`P.ambient` express the degree of `P.x` as the dimension of the named blocks with the
two lengths interchanged. By `I.dim` the interchange preserves each product. Thus
`degree_x` gives the same sum, `MixedReplacement.degree c.X.dim` of the ambient multiset.

## Splitting at the two labels

`pos_degree` uses `B.twist_dim` to remove the character twist in the positive key.
`dimension_plus_add_minus` partitions the indexed blocks according to whether the label
vanishes on the index. The extra multiset `bad` and its conjugate dual both stay on the
positive side, so the two dimensions add to the entire key degree. At zero the negative
side is empty. This gives `pos_degree_zero` and the first equality.

At the flip, `mem_minus_component` shows that any negative block is `P.p.gl j` for
some `j`. The residual component is zero, and away from all inserted GL positions every
summand defining the flip component vanishes. Hence the unique negative block equals
`c.pres.gl c.T.j` by `P.gl`. Its dimension is $h a b$ by `dim_gl`, using `c.T.ldim`,
`c.T.adim` and `c.X.gl`. This is the degree of the last member by `Y.glDim`.
Splitting the family sum by `Fin.sum_univ_castSucc` and cancelling this common dimension
from the two totals gives the second equality.
