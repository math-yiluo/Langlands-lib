# Local rigid factors at a rational reference pair

In the proof of Proposition 4.4.1 of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), the comparison starts by evaluating the normalized rigid factor at a reference pair. The local convention is (5.1) of Kaletha, *Rigid inner forms of real and p-adic groups* (2016).

Fix a matched pair of tori, a lift of the reference conjugation, the completed reference points, and local pinning data for which the given torus identification is admissible. Write $c_v$ for the projection to the completed torus of the localization of the lifted cocycle. Write $s_v$ for `matchedPoint`, the restriction of the refinement transported to this torus. For any input function $\Delta$ on the local endoscopic and quasi-split groups, `RefinedFamily.isRigidFactorValue` exhibits

$$
\Delta(\gamma_0,\delta_0^*)\,\langle c_v,s_v\rangle^{-1}
$$

as a value of `IsRigidFactorValue` at $(\gamma_0,\delta_0)$ on the inner form. `RefinedFamily.referenceValue` gives this expression as a function of the quasi-split evaluation. Here $\gamma_0$ is the endoscopic image. An evaluation with a fixed lift in a $z$-pair can be supplied through the input function at that image. No normalization, independence of the lift, or uniqueness of the value is assumed or proved for this arbitrary function.

`RefinedFamily.isRigidFactorTerms` supplies the witnesses. The completed choices give maximal tori, and the inverse of the matched isomorphism goes from the endoscopic torus to the quasi-split torus. `LocalReference` supplies the point identities and the equality of the geometric centralizer with the torus image. Restriction of the inclusion to that centralizer is equivariant and bijective, respects the center, and carries $c_v$ to the local invariant by `ReferenceLift.map_projectedClass`. The quotient square and `matchedPoint_transported` give precisely the required transport of the refinement. Surjectivity of all projections of the local band follows over the algebraic closure in characteristic zero.
