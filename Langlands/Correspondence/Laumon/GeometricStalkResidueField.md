# Geometric stalks at geometric points over the same point

Module `Langlands.Correspondence.Laumon.GeometricStalkResidueField`, namespace
`Langlands.Henniart.Laumon`. Up to dimension, a geometric stalk of a sheaf depends only on the
point under the geometric point, provided the sheaf is lisse on the spectrum of that point's
residue field. The module proves this by factoring both geometric points through the spectrum
`Spec κ(x)` of the residue field. A lisse sheaf on that irreducible scheme has geometric stalks of
constant dimension. On a scheme with noetherian underlying space, the cohomology sheaves of a
bounded constructible complex always satisfy the condition. This gives the corollary
`finrank_geometricStalkFunctor_curveCohomologySheaf_eq_of_base_eq`, which assumes that
noetherian hypothesis.

The comparison is derived in this module and is not taken from the literature. It serves the
following passages of Laumon 1987. By Remarque (2.1.2.1), p. 152, a `ℚ̄_ℓ`-sheaf on the generic
point of a henselian trait is identified with a Galois module through its fibre at the geometric
point `η̄`, so its rank is the dimension of that fibre. By (2.2.1), p. 155, the rank of the local
monodromy of a `ℚ̄_ℓ`-sheaf on a smooth connected curve equals its generic rank. The module
`Langlands.Correspondence.Laumon.InfinityMonodromyRankProof` applies the comparison at the
generic point of the affine line.

## Results

Let `l` be a prime, `X` a scheme and `x ∈ X` a point with residue field `κ(x)`.

- `exists_specMap_comp_fromSpecResidueField`: a morphism `s : Spec K ⟶ X` from the spectrum of a
  field whose closed point maps to `x` factors as `Spec.map a ≫ X.fromSpecResidueField x` for a
  ring map `a : κ(x) → K`. Mathlib's
  `Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField` supplies the factorization.
- `finrank_geometricStalkFunctor_eq_of_base_eq`: let `H` be an `l`-adic sheaf on `X` whose
  pullback along `X.fromSpecResidueField x : Spec κ(x) ⟶ X` is lisse. Let `s : Spec K ⟶ X` and
  `s' : Spec K' ⟶ X` be geometric points (`K`, `K'` algebraically closed) whose closed points map
  to `x`. Then the geometric stalks of `H` at `s` and at `s'` have the same dimension over
  `ℚ̄_l` (`PadicAlgCl l`).

  Proof: both points factor through `Spec κ(x)`. Then `finrank_geometricStalkFunctor_comp`
  (module `Langlands.Correspondence.Laumon.LisseStalkDimension`) reduces both stalks to geometric
  stalks of the pullback of `H` to `Spec κ(x)`. A lisse sheaf on the irreducible scheme `Spec κ(x)`
  has stalks of the same dimension at all geometric points (weil-conjectures'
  `IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq`).
- `finrank_geometricStalkFunctor_curveCohomologySheaf_eq_of_base_eq`: let `X` have noetherian
  underlying space, `K ∈ Dᵇc(X)⟦ℚ̄_ℓ⟧` and `i ∈ ℤ`. Then the geometric stalks of the cohomology
  sheaf `curveCohomologySheaf ℓ X K i` at two geometric points whose closed points have the same
  image have the same dimension. This is the previous result: the pullback of the cohomology
  sheaf to the spectrum of any field is lisse
  (`isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField`, module
  `Langlands.Correspondence.Laumon.CohomologySheafConstructible`).
