import Langlands.Global.AdelicConstantTermDirectionalGrowth
import Langlands.Automorphic.GroupSchemeParabolicWeilMeasure

/-! # Left invariance of unipotent constant terms -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left]

/-- Let `j : U → G` be a closed immersion with compact rational quotient `U(F) \ U(𝔸)`, and let
`f` be left invariant under the images of the rational points of `U`. Then
`subgroupConstantTerm F j f` is left invariant under the adelic points of the image of `j`: right
translation preserves the normalized quotient measure. -/
theorem subgroupConstantTerm_mul_of_mem (j : U ⟶ G) [IsClosedImmersion j.hom.hom.left]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j))]
    (f : AdelicGroupPoints F G → ℂ)
    (hfR : ∀ (q : RationalGroupPoints F U) x, f (map F U G j (rational F U q) * x) = f x)
    {v : AdelicGroupPoints F G}
    (hv : v ∈ AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j))
    (g : AdelicGroupPoints F G) :
    subgroupConstantTerm F j f (v * g) = subgroupConstantTerm F j f g := by
  let V := SubgroupFunctor.range j
  let Uₐ := AdelicSubgroupPoints.adelicPoints F G V
  let Γ := AdelicSubgroupPoints.rationalSubgroup F G V
  have hclosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  have : IsClosed (Uₐ : Set (AdelicGroupPoints F G)) := hclosed
  let : LocallyCompactSpace Uₐ := hclosed.locallyCompactSpace
  let : PolishSpace Uₐ := hclosed.polishSpace
  let : BorelSpace (AdelicSubgroupPoints.RationalQuotient F G V) :=
    AdelicSubgroupPoints.rationalQuotientBorelSpace F G V
  let : (Measure.haar : Measure Uₐ).IsMulRightInvariant :=
    AdelicSubgroupPoints.haar_isMulRightInvariant_of_compactRationalQuotient F G V
  let v' : Uₐ := ⟨v, hv⟩
  have hT : MeasurePreserving (LeftCosetSpace.rightTranslate Γ v')
      (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V)
      (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V) := by
    have h := LeftCosetSpace.measurePreserving_rightTranslate_haarQuotientMeasure Γ
      (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G V) v'
    refine ⟨h.measurable, ?_⟩
    unfold AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure
      AdelicSubgroupPoints.rationalQuotientHaarMeasure
    rw [Measure.map_smul, h.map_eq]
    exact h.measurable.aemeasurable
  let J (x : AdelicGroupPoints F G) : AdelicSubgroupPoints.RationalQuotient F G V → ℂ :=
    LeftCosetSpace.lift Γ (fun u : Uₐ => f (u.val * x)) (fun r u => by
      obtain ⟨q, hq⟩ := (mem_rationalSubgroup_range_iff j r.val).mp r.2
      change map F U G j (rational F U q) = r.val.val at hq
      change f ((r.val.val * u.val) * x) = _
      rw [← hq, mul_assoc, hfR q])
  have hJ (x : AdelicGroupPoints F G) (z : AdelicSubgroupPoints.RationalQuotient F G V) :
      J x z = f ((Quotient.out z : Uₐ).val * x) := by
    conv_lhs => rw [← Quotient.out_eq z]
    rfl
  have hJv : J (v * g) = J g ∘ LeftCosetSpace.rightTranslate Γ v' := by
    funext z
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective Γ z
    change f (y.val * (v * g)) = f ((y.val * v) * g)
    rw [mul_assoc]
  unfold subgroupConstantTerm
  simp_rw [← hJ]
  rw [hJv]
  exact hT.integral_comp
    (LeftCosetSpace.rightTranslateHomeomorph Γ v').measurableEmbedding _

end Langlands.Global
