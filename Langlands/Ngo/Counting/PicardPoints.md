# Local Picard points from a model of the centralizer

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.2.2–5,
uses a smooth model with connected fibres to describe the geometric
points of the local Picard group and to determine the volume in the local
mass formula. This module handles the group of points and the descent of
its fixed classes. The group construction only uses an affine flat model
of finite type with a specified generic fibre.

Let `J` be a commutative group scheme over a valued field `F`, `M` an
integral model of `J`, and `L` a valued extension. `PicardPoints M L` is

\[
  J(L) / M(\mathcal O_L),
\]

where the denominator denotes the image defined using the generic fibre
identification of the base-changed model. `picardClass` is the surjective
quotient map. `picardClass_extend_eq_one` proves that its composite with
extension from `J(F)` has kernel exactly the image of `M(𝒪_F)`. Indeed,
the class vanishes precisely on the extended model's integral points, and
`IntegralModel.mem_integralPoints_rationalExtend_iff_valued` reflects and
preserves this condition. Over a nonarchimedean local field and for affine
`J`, `integralOpen` and `integralOpen_compact` bundle the original image
as a compact open subgroup in the rational point topology.

A coefficient automorphism `σ` over `F` preserving and reflecting
integrality induces `picardAut`. The integral-point automorphism theorem
for the base-changed model gives equality of the image subgroup with
itself. Hence conjugation descends to an automorphism of the quotient.
It fixes classes extended from `J(F)`.

For the converse `picardAut_fixed_iff` assumes that `J` is affine, all
fixed scalars come from `F`, and the equation `k σ(d) = d` has a solution
in the integral subgroup for every `k` in that subgroup. If the class of
`a` is fixed, take `k = a⁻¹ σ(a)`. Then `a d` represents the same class
and is fixed as a point. The lemma `exists_rationalExtend_of_fixedAut`
descends this point. For any affine group scheme it restricts the values
of the coordinate homomorphism to the image of `F` and uses the inverse
of the field inclusion onto its image. This argument works for a single
automorphism even for transcendental extensions. The integral Lang
equation and the fixed field computation require separate proofs in a
Frobenius application.
