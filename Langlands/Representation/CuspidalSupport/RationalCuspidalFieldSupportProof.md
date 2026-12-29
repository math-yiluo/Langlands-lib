# Averaging, matrix coefficients and admissibility of cuspidal representations

`Langlands.CuspidalSupport.GeneralCoefficients.rationalCuspidalSupport`
proves `RationalCuspidalSupportStatement`. The source is Henniart and
Vignéras, *Representations of a reductive p-adic group in characteristic
distinct from p*, arXiv:2010.06462v3
(`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`),
§3.3, pp. 8–10, Propositions 3.8 and 3.10, and §4, pp. 15–17, Definition
4.1 and Proposition 4.10(ii),(iv). The implication from cuspidality to
$Z$-compactness in (ii) uses ordinary coinvariants for the images of the
rational points of the unipotent radicals of all proper parabolics. The
proof obtains compactness of both projected supports from the same linear
map bound. It uses irreducibility only to deduce admissibility, the
cuspidal case of the dimension assertion in (iv).

## Availability of averaging levels

`exists_averagingLevel` works for any affine group scheme of finite type
in the stated local field setting. Since $p=\operatorname{char}(\kappa_F)$
is prime, if its image in $k$ were zero then `CharP.ringChar_of_prime_eq_zero`
would give $\operatorname{char}(k)=p$. Thus $p$ is a unit in $k$.

Use `affineLinearEmbeddingStatement` to choose a closed linear embedding
and `IntegralModel.SchematicClosureConstruction.closureModel` to take the
schematic closure in the standard integral model of the general linear
group. `LocalFieldIntegralModel.congruenceNeighborhoodBasis_proof` puts a
positive congruence subgroup inside each open subgroup, using its identity
neighborhood. With the topology of the rational points this subgroup is
open and pro-$p$ by `localFieldCongruenceOpenSubgroup` and
`localField_isProP_congruenceSubgroupAt`. Hence it is compact, and
`Compact.InvertibleProOrder.of_isProPSubgroup` applies. Neither a smooth
integral model nor specific choices of compact subgroups enter the result.

## Two targets of the linear support theorem

Write $H=G(F)$, $Z=Z(H)$ and $\rho$ for the given smooth action on $V$.
`rationalCuspidalLinearSupport` gives the ordinary standard test directly.
Assume its vanishing condition. For a linear map $L$ invariant on the right
under an open subgroup $J$, meaning $L\rho(j)=L$ for $j\in J$, it gives
compactness of the image of $\{g:L(\rho(g)x)\ne 0\}$ in $H/Z$.

1. Use target $V$ and $L=e_J$ at any compact open level of invertible
   pro-order. `Compact.normalizedAverage_apply` is exactly the required
   invariance.
2. Use target $k$ and take $L$ to be the underlying linear functional of
   a smooth dual vector. Choose an open subgroup fixing it under the dual
   action. Evaluating the fixed-vector equation for $j^{-1}$ at $y$ gives
   $L(\rho(j)y)=L(y)$. The resulting support is the projected support of
   `matrixCoefficient`. Apply `isCompact_iUnion` over the finite family.

The two applications instantiate the target universe separately, so no
identification of the field and vector space universes is needed.

## Admissibility

For $A$ irreducible use `ZCompact.isAdmissible` with the full center.
`rationalCenterAlmostFG` gives a compact open normal subgroup of the center
with finitely generated quotient. For each vector and each open subgroup,
choose a smaller averaging level as above. Its projected support itself
witnesses `ZCompact.BoundedMod` by the first application of the linear
support theorem. The second conjunct of the resulting `IsAdmissible`
gives finite dimension of the fixed vectors of any open subgroup. There is
no central character or coefficient-field splitting hypothesis.
