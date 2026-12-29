# Almost finite generation of the full center

`Langlands.CuspidalSupport.GeneralCoefficients.rationalCenterAlmostFG` applies
to a connected reductive group $G$ over a nonarchimedean local field $F$ of
either characteristic. Give $G(F)$ its canonical rational point topology
`pointTopology` and its full abstract center $Z$ the subgroup topology.
The theorem gives a compact open normal subgroup $K$ of $Z$ such that
$Z/K$ is finitely generated. It requires no choice of representation or
coefficient field.

Henniart and Vignéras, *Representations of a reductive p-adic group in
characteristic distinct from p*, arXiv:2010.06462v3
(`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`),
call this property almost finite generation in Definition 3.1 on p. 6.
They assert it for the center at the start of p. 15 in §4 and use it as a
hypothesis in the admissibility criterion of Proposition 3.8 on p. 9.
Only the existence of such a subgroup is needed here.

The proof restricts the rational character valuation homomorphism
`Plancherel.rationalValuationImageProjection` to $Z$. Its kernel $K$ is
normal. By `rationalValuationImageProjection_ker` it is the preimage of the
common norm kernel under the inclusion of $Z$, so `isOpen_rationalCommonNormKernel`
gives openness. Its image under that inclusion is precisely the intersection
of the common norm kernel with $Z$. The intersection is compact by
`isCompact_rationalCommonNormKernel_inf_center`, and the topology induced
on $Z$ therefore makes $K$ compact.

The restricted homomorphism induces an injection of $Z/K$ into the valuation
image of $G(F)$ by `QuotientGroup.kerLift_injective`. Both groups are
abelian. The target is finitely generated over $\mathbb Z$ by
`rationalReductiveImage_free_finite`. Since $\mathbb Z$ is Noetherian,
`Module.Finite.of_injective` gives finite generation of the domain as an
integer module, equivalently as a group.
