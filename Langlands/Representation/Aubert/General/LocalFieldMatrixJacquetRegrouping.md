# Jacquet restriction of the matrix Aubert operator, regrouped by refinement

This module computes the normalized Jacquet restriction along a block shape
`C` of the unadjusted matrix Aubert operator. The result is a signed sum over
the refinements of `C` in which only one permutation occurs: the permutation
that reverses the blocks of `C`. This is the class calculation in the proof of
Aubert's Theorem 1.7(2) for `GL_n`, up to formula (1.9) and the computation of
its coefficients (see [Source](#source)). The module
[`LocalFieldMatrixQuasicuspidalJacquetExchangeProof`](LocalFieldMatrixQuasicuspidalJacquetExchangeProof.md)
evaluates the surviving terms on a class whose reversed Jacquet module is
quasicuspidal.

All declarations are in `Langlands.Aubert.General.RationalPointFamily.GL`.
They hold for every field `F` with `LocalFieldData F`, of characteristic zero
or positive characteristic. The carrier universe of the representations is
`max (u + 1) v`.

## Notation

Fix `h : LocalFieldMatrixParabolicExactLength T n`, the finite-length and
exactness witness for the normalized induction and Jacquet functors of every
block shape of `n`. For a block shape `B` and a refinement `S` of `B`,
`SmoothRep.FiniteLengthGrothendieckGroup.map` turns the normalized functors
into integer-linear maps of exact finite-length Grothendieck groups:

- `i_B` and `r_B` from normalized parabolic induction and normalized Jacquet
  restriction along `B`, between the Levi of `B` and `GL_n(F)`, built from `h`;
- `i_{B,S}` and `r_{B,S}` from normalized refined induction and normalized
  refined Jacquet restriction, between `refinedLevi F B S` and the Levi of
  `B`, built from a witness `LocalFieldMatrixRefinementExactLength T B`.

With these maps, `localFieldMatrixAlternatingOperator T n h` is
`D = Σ_B (-1)^(n - B.length) i_B ∘ r_B`.

For block shapes `K`, `L` and a permutation `w` of `Fin n`,
`CuspidalSupport.ConjugatesLevi K L w` states that conjugation by the
permutation matrix of `w` maps the Levi of `K` onto the Levi of `L`. Given
such a proof `hw`, `CuspidalSupport.leviTransportK0 F K L w hw` transports
classes along this conjugation. For a refinement `R` of `C`, the flattened
shape `C.flatten R` concatenates the blocks of all `R i`, and
`Geometric.flattenedLeviK0 F C R` is the linear equivalence from classes of
`refinedLevi F C R` to classes of the Levi of `C.flatten R`, by pullback along
the flattened-Levi isomorphism.

`Aubert.refinementSignExponent C Q` is `Σ_i (C.size i - (Q i).length)`, the
number of simple roots of the Levi of `C.flatten Q`. The permutation
`C.reversePermutation` reverses the order of the blocks of `C` and keeps the
order inside each block.

## Definitions

- `localFieldJacquetGeometricTerm T h B C R w hw hc`, for
  `hw : ConjugatesLevi B (C.flatten R) w` and a refinement witness `hc` for
  `C`, is
  `i_{C,R} ∘ (flattenedLeviK0 F C R)⁻¹ ∘ leviTransportK0 F B (C.flatten R) w hw ∘ r_B`.
  It restricts to the Levi of `B`, transports by `w` to the Levi of
  `C.flatten R`, identifies that Levi with `refinedLevi F C R`, and induces to
  the Levi of `C`.
- `localFieldCanonicalJacquetGeometricTerm T h C R w hc` is this term for a
  chosen shape `B` with `ConjugatesLevi B (C.flatten R) w`, if such a shape
  exists, and `0` otherwise.
- `localFieldCanonicalJacquetGeometricTerm_eq` proves that the canonical term
  equals the term for every such `B`. The shape is unique:
  `Geometric.blockShape_eq_of_conjugatesLevi_same_target` derives `K = L` from
  `ConjugatesLevi K D w` and `ConjugatesLevi L D w`, because conjugation by `w`
  is injective on subgroups and a block shape is determined by its standard
  Levi subgroup. So the canonical term depends only on `C`, `R` and `w`.

## The class of a geometric piece

`localFieldFlattenedGeometricTerm_apply` takes block shapes `B`, `C`, a
permutation `w` and refinements `S` of `B` and `R` of `C` with
`sourceLevi F B C w = refinedLevi F B S` and
`sourceLevi F C B w⁻¹ = refinedLevi F C R`, together with refinement witnesses
for `B` and `C`. Let `P` be the geometric piece functor
`AllField.CuspidalSupport.geometricPieceSmoothFunctor F T B C w S R hS hR` on
smooth representations of the Levi of `B`. For every finite-length smooth
representation `A` of `GL_n(F)`, with normalized Jacquet module `J` along `B`,
and every finite-length witness for `P(J)`, the theorem states
`[P(J)] = localFieldCanonicalJacquetGeometricTerm T h C R w hc [A]`.

The proof combines four identities. Put `x = [A]`, `c_B = flattenedLeviK0 F B S`,
`c_C = flattenedLeviK0 F C R` and
`t = Geometric.refinedIntersectionTransportK0 F B C w S R hS hR`.

1. `Geometric.conjugatesLevi_flattened_intersections` gives
   `ConjugatesLevi (B.flatten S) (C.flatten R) w`. It needs neither minimality
   of `w` nor a whole target. By `localFieldCanonicalJacquetGeometricTerm_eq`,
   the canonical term is the term with source `B.flatten S`.
2. `localFieldGeometricPieceClass_eq_refined` (in the module
   `LocalFieldMatrixInductionCommutationProof`) gives
   `[P(J)] = i_{C,R}(t(r_{B,S}[J]))`, and `[J] = r_B x` by
   `map_ofRepresentation`.
3. `Geometric.flattenedLeviK0_comp_refinedIntersectionTransportK0` gives
   `c_C ∘ t = leviTransportK0 F (B.flatten S) (C.flatten R) w ∘ c_B`.
4. Restriction in stages, `localFieldIteratedJacquetMap_eq_flattened` (in the
   module `LocalFieldMatrixInvolutivityProof`), gives
   `c_B ∘ r_{B,S} ∘ r_B = r_{B.flatten S}`.

By 3 and 4, `t(r_{B,S}(r_B x)) = c_C⁻¹(leviTransportK0 (r_{B.flatten S} x))`.
Applying `i_{C,R}` and using 2 gives the term with source `B.flatten S`.

## The regrouped sum

`localFieldMatrixJacquet_reversalSum` assumes `0 < n` and refinement witnesses
`hR B` for every block shape `B`. For every block shape `C` it states

`r_C ∘ D = Σ_Q (-1)^(refinementSignExponent C Q) • localFieldCanonicalJacquetGeometricTerm T h C Q C.reversePermutation (hR C)`,

the sum running over the refinements `Q` of `C`. Write `t(Q, w)` for the
canonical term of `C`, `Q` and `w`.

1. *Geometric data.* For each `B`, `localFieldMatrixGeometricGrothendieck F T n hn B C`
   supplies, for each `w : MinimalRepresentatives B C`, refinements `S B w` of
   `B` and `R B w` of `C` with the intersection properties above, an
   enumeration `e B : Fin (m B) ≃ MinimalRepresentatives B C`, and the class
   formula: for every finite-length smooth representation `A'` of the Levi of
   `B`, the normalized Jacquet module along `C` of the normalized induction of
   `A'` has the class `Σ_a [P_a(A')]` of its geometric pieces. The proof
   chooses these data for all `B` at once (`choose`).
2. *One summand.* For each `B`,
   `r_C ∘ i_B ∘ r_B = Σ_{w : MinimalRepresentatives B C} t(R B w, w)`. By
   `SmoothRep.FiniteLengthGrothendieckGroup.hom_ext_object` it suffices to
   check this on the class of a finite-length smooth representation `X` of
   `GL_n(F)`. The class formula for the Jacquet module of `X` along `B`
   expresses the left side as a sum of geometric piece classes.
   `localFieldFlattenedGeometricTerm_apply` rewrites each of them as
   `t(R B w, w)`, and `Fintype.sum_equiv` reindexes the sum along `e B`.
3. *Expansion.* Linearity of `r_C` gives
   `r_C ∘ D = Σ_B (-1)^(n - B.length) • Σ_w t(R B w, w)`.
4. *Coefficients.* `Geometric.jacquetRefinementSignedSum_eq` (in the module
   `Langlands.Representation.Geometric.JacquetRegrouping`), applied to
   `f w Q = t(Q, w)`, turns this into the right side. Its proof writes the
   double sum as `Σ_w Σ_Q (Σ_B a(B, w, Q)) • f w Q` over all permutations `w`
   and refinements `Q` of `C`. Here `a(B, w, Q)` is `(-1)^(n - B.length)` if
   `w` is a minimal representative for `B` and `C` and
   `blockWeyl C ⊓ (blockWeyl B).comap (MulAut.conj w⁻¹) = blockWeyl (C.flatten Q)`,
   and `0` otherwise. For a minimal representative the last condition is
   equivalent to `R B w = Q`. `Geometric.pointwiseJacquetCoefficientStatement`
   evaluates `Σ_B a(B, w, Q)` as `(-1)^(refinementSignExponent C Q)` if
   `w = C.reversePermutation`, and `0` otherwise.

## Source

The calculation is in the proof of Aubert, *Dualité dans le groupe de
Grothendieck de la catégorie des représentations lisses de longueur finie d'un
groupe réductif p-adique*, Trans. Amer. Math. Soc. 347 (1995), Theorem 1.7(2),
second formula `r_{L_J} ∘ D_G = Ad(w_J) ∘ D_{L_{J'}} ∘ r_{L_{J'}}` with
`J' = w_J⁻¹(J)`, stated on printed p. 2181 and proved on printed
pp. 2182–2183 (`aubert-1995-duality`). For `G = GL_n` a subset `I` of the
simple roots corresponds to a block shape `B`, with `|I| = n - B.length`; the
subset `J` corresponds to `C`. A subset `K` of `J` corresponds to a refinement
`Q` of `C`, with `|K| = refinementSignExponent C Q`. The element `w_J`
corresponds to `C.reversePermutation`, and `Ad(w)` to Levi transport.

On printed p. 2182, Aubert applies the geometric lemma (1.3) to each term
`r_{L_J} ∘ i_{L_I} ∘ r_{L_I}` of `r_{L_J} ∘ D_G` and combines the two
restrictions by transitivity (1.1). Each resulting term is induction to `L_J`
from an intersection Levi, composed with `Ad(w)`, composed with restriction
from `G` to an intersection Levi inside `L_I`. He then moves `Ad(w)` to the
left, regroups the sum by `w` in formula (1.9), and computes, for each
`K ⊂ J`, the coefficient `Σ (-1)^{|I|}` over the `I ⊂ S_w` with
`w(I) ∩ J = K`. It is `(-1)^{|K|}` if `w(S_w) ⊂ J` and zero otherwise, and
`w(S_w) ⊂ J` forces `w = w_J` (printed p. 2183).

`localFieldJacquetGeometricTerm` is the composite of induction, transport and
restriction of the first display, with the restrictions already combined; the
Lean proof does not move the transport to the left. Steps 1–3 of the
regrouped sum are (1.3) with transitivity, and
`localFieldFlattenedGeometricTerm_apply` computes one term. Step 4 is the
coefficient computation and the identification `w = w_J`.

## Dependencies

The declarations of this module depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. Their inputs are the following.

| Input | Module | Use |
| --- | --- | --- |
| `localFieldMatrixGeometricGrothendieck` | `LocalFieldMatrixGeometricGrothendieckProof` | geometric class formula (regrouped sum, step 1) |
| `localFieldGeometricPieceClass_eq_refined` | `LocalFieldMatrixInductionCommutationProof` | class of a geometric piece |
| `localFieldIteratedJacquetMap_eq_flattened` | `LocalFieldMatrixInvolutivityProof` | restriction in stages |
| `Geometric.jacquetRefinementSignedSum_eq` | `Langlands.Representation.Geometric.JacquetRegrouping` | coefficients (regrouped sum, step 4) |
| `Geometric.flattenedLeviK0_comp_refinedIntersectionTransportK0` | `Langlands.Representation.Geometric.InducedPieceGrothendieck` | flattened intersection transport |
| `Geometric.conjugatesLevi_flattened_intersections` | `Langlands.Representation.Geometric.FlattenedIntersectionTransport` | conjugacy of the flattened intersections |
| `Geometric.blockShape_eq_of_conjugatesLevi_same_target` | `Langlands.Representation.Geometric.JacquetPieceGrothendieck` | uniqueness of the source shape |

The modules in the first three rows are under
`Langlands.Representation.Aubert.General`.

The transitive dependencies were computed at Library commit
`be365dd70f1f96fa2af1c43696f5ca70998bb4ae` by the method described on the
page of `LocalFieldMatrixQuasicuspidalJacquetExchangeProof`.
`localFieldMatrixJacquet_reversalSum` reaches 5,632 project constants, 71 of
them in classification modules: the 67 constants reached by
`localFieldMatrixParabolicPreservation`, listed on
[its page](LocalFieldMatrixParabolicPreservationProof.md), and the four
`ProductLeviMinimalIndex` lemmas `blockIndex_flatten_index`,
`blockIndex_flatten_index_eq_iff`, `blockIndex_eq_flatten` and
`blockWeyl_flatten_le`, which `jacquetRefinementSignedSum_eq` reaches. These
four relate block indices of a shape and of its flattened refinements.
`localFieldFlattenedGeometricTerm_apply` reaches three classification
constants: `Langlands.FiniteLengthAssembly.finiteLength_comp_surjective_iff`,
`Langlands.FiniteLengthAssembly.length_comp_surjective` and
`Langlands.GeneralLinear.BlockShape.determinant_eq_one_of_mem_unipotentSubgroup`.
The two definitions and `localFieldCanonicalJacquetGeometricTerm_eq` reach
only the first two.
