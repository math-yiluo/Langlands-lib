# The closed points of the affine line

The module `Langlands.Correspondence.Laumon.FourierLineFinitePointsProof` proves
`Langlands.Henniart.Laumon.FourierLineFinitePointsStatement` of the module
`Langlands.Correspondence.Laumon.FourierZeroExtensionInputs`, as the theorem
`Langlands.Henniart.Laumon.fourierLineFinitePoints`. For a finite field `k` and the affine line
`A = 𝔸¹_k = Spec k[x]` (`fourierLine k`), the statement has four parts:

1. the origin `fourierPoint k 0` has finite residue field (it lies in `finitePoints`);
2. the origin has degree `[κ(0) : k] = 1` (`degreeOver`);
3. every point of `A` outside `𝔾_m = D(x)` (`gmOpen k`) is the origin;
4. every point `z` of `𝔾_m` with finite residue field is `fourierBaseChangePoint k k₁ a₁`, the
   image under `A_{k₁} → A` of the rational point `a₁` of `A_{k₁}`, for some finite field
   `k₁ ⊇ k` and some `a₁ ≠ 0` in `k₁`.

These are elementary facts about the primes of `k[x]`. The derivation of Laumon's Corollaire
(2.3.1.3) (G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), p. 159) uses them to run over the closed points
of `A`. There the point `z` of part 4 is taken with `k₁ = κ(z)` and `a₁` the residue of `x`
at `z`.

## Contents

| Declaration | Content |
| --- | --- |
| `rationalPointHom_comp_fourierLine_hom` | the rational point `a : Spec k → A` is a section of the structure morphism `A → Spec k` |
| `fourierPoint_mem_finitePoints` | over a finite field, the rational point `a` has finite residue field |
| `degreeOver_fourierPoint` | the rational point `a` has degree `1` over `k` |
| `base_mem_gmOpen_iff` | the image of a point `g : Spec K → A`, `K` a field, lies in `𝔾_m` if and only if the coordinate of `g` is nonzero |
| `fourierPoint_zero_not_mem_gmOpen` | the origin is not in `𝔾_m` |
| `isoSpecPolynomial_hom_asIdeal_of_not_mem_gmOpen` | a point of `A` outside `𝔾_m` is the prime `(x)` of `k[x]` |
| `eq_fourierPoint_zero_of_not_mem_gmOpen` | the origin is the only point of `A` outside `𝔾_m` |
| `exists_eq_fourierBaseChangePoint` | part 4 above |
| `fourierLineFinitePoints` | `FourierLineFinitePointsStatement` |

## Proofs

- **Parts 1 and 2.** The rational point `a` of `A` is `rationalPointHom k a`, built with
  `AffineSpace.homOfVector` over the identity of `Spec k`, so it is a section of the structure
  morphism (`AffineSpace.homOfVector_over`). The image of the closed point under a section has
  residue field `k`. Part 1 is `Scheme.Hom.mem_finitePoints_of_comp_eq_id` and part 2 is
  `Scheme.Hom.degreeOver_eq_one_of_comp_eq_id`, both from weil-conjectures'
  `WeilConjectures.PointCount`.
- **Membership in `𝔾_m`.** `𝔾_m` is the basic open of the coordinate `x`. Its preimage under
  `g : Spec K → A` is the basic open of `g^*(x)` (`Scheme.preimage_basicOpen_top`). In the field
  `K` this function is either a unit, with basic open everything (`Scheme.basicOpen_of_isUnit`),
  or `0`, with empty basic open (`Scheme.basicOpen_zero`). For the origin `g^*(x) = 0`
  (`AffineSpace.homOfVector_appTop_coord`), so the origin is not in `𝔾_m`.
- **Part 3.** Under the isomorphism `A ≅ Spec k[X]` of weil-conjectures
  (`affineLine.isoSpecPolynomial`), a point is outside `𝔾_m` if and only if its prime contains
  `X` (`affineLine.isoSpecPolynomial_inv_mem_basicOpen_iff`). The ideal `(X)` is maximal, `X`
  being irreducible (`PrincipalIdealRing.isMaximal_of_irreducible`, `Polynomial.irreducible_X`).
  So a proper prime containing `X` equals `(X)`. Both the point `z` and the origin are outside
  `𝔾_m`, so they have the same image in `Spec k[X]`. An isomorphism is injective on points
  (`Scheme.Hom.isOpenEmbedding`), so `z` is the origin.
- **Part 4.** Let `κ = κ(z)`, a finite field since `z ∈ finitePoints`, and make it a
  `k`-algebra by `Scheme.Hom.residueFieldAlgebraMap`. Let `s : Spec κ → A` be the canonical
  morphism (`Scheme.fromSpecResidueField`), whose image is `z`, and let `a₁ ∈ κ` be the
  coordinate `s^*(x)`. Then `a₁ ≠ 0` by the membership criterion, since `z ∈ 𝔾_m`. The composite
  of the rational point `a₁ : Spec κ → A_κ` with the base change map `A_κ → A`
  (`fourierLineBaseChange`) equals `s`. By `AffineSpace.hom_ext` it suffices to compare the
  maps to `Spec k` and the coordinates. Both maps to `Spec k` are `Spec` of the algebra map
  `k → κ`: on one side by `AffineSpace.map_over` and `AffineSpace.homOfVector_over`, on the
  other by `Scheme.Hom.specMap_residueFieldAlgebraMap`. Both coordinates are `s^*(x)`, by
  `AffineSpace.map_appTop_coord` and `AffineSpace.homOfVector_appTop_coord`. So
  `fourierBaseChangePoint k κ a₁` is the image of the closed point under `s`, which is `z`.

The instance `fourierLine_smoothOfRelativeDimension` identifies the affine line over any field as smooth of relative dimension one.
