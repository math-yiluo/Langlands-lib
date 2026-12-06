import Langlands.Global.AdelicIntertwiningOperator
import Langlands.Global.RankinSelberg.DualWhittakerCore.DualCuspidal
import Langlands.GroupScheme.GeneralLinearPermutationConjugation
import Langlands.GroupScheme.GeneralLinearSmoothProof

/-! # The adelic intertwining integral for a swap of two blocks -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Opposite
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.GeneralLinear (twoBlockWeight twoBlockWeight_inl twoBlockWeight_inr)
open Langlands.Automorphic (blockEquiv blockSwap blockSwap_inv_apply)
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

variable {a b n : ℕ} (hab : a + b = n)

/-- The permutation taking the source blocks `(a, b)` to the target blocks `(b, a)`
pulls back the target weight to the complement of the source weight. -/
theorem twoBlockWeight_blockSwap_inv (hba : b + a = n) (k : Fin n) :
    twoBlockWeight hba ((blockSwap hab)⁻¹ k) = 1 - twoBlockWeight hab k := by
  obtain ⟨i, rfl⟩ := (blockEquiv hab).surjective k
  rw [blockSwap_inv_apply]
  cases i <;> simp only [Sum.swap_inl, Sum.swap_inr, blockEquiv, twoBlockWeight_inl,
    twoBlockWeight_inr, sub_zero, sub_self]

variable {F : Type u} [Field F] [NumberField F]

local notation "GLG" => Langlands.GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

private local instance : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance : LocallyOfFiniteType (GLG).X.hom :=
  haveI : Smooth (GLG).X.hom := smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

/-- The rational permutation point sending the blocks of sizes `(a, b)` to those of
sizes `(b, a)` in reverse order. -/
def blockSwapPoint : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (GLG).X :=
  permPoint (CommRingCat.of F) (blockSwap hab)⁻¹

set_option maxHeartbeats 800000 in
/-- The rational stabilizer of the two-block swap is trivial. The two radicals in the
intersection have complementary weights on the target numbering. -/
theorem intertwiningRationalSubgroup_blockSwap_eq_bot
    {P U V : GroupScheme (Spec (CommRingCat.of F))}
    (p : P ⟶ GLG) (iU : U ⟶ P) (j : V ⟶ GLG) (hba : b + a = n)
    (hU : SubgroupFunctor.range (iU ≫ p) =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hab))
    (hV : SubgroupFunctor.range j =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hba)) :
    intertwiningRationalSubgroup F p iU j (innerAdelicPoint F GLG (blockSwapPoint (F := F) hab)) =
      ⊥ := by
  let T := (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (Adeles F)))
  let e := pointsEquiv (Fin n) (CommRingCat.of F) T
  let w := innerAdelicPoint F GLG (blockSwapPoint (F := F) hab)
  let τ := (blockSwap hab)⁻¹
  have hw : e w = permGL _ τ :=
    pointsEquiv_constantPoint_permPoint (CommRingCat.of F) τ T
  apply le_antisymm _ bot_le
  intro v hv
  have ht (x : AdelicGroupPoints F GLG) (hx : x ∈ (SubgroupFunctor.range j).carrier T) :
      e x ∈ blockUnipotentSubgroup _ (twoBlockWeight hba) := by
    rw [hV] at hx
    exact hx
  have hs := ((mem_intertwiningRationalSubgroup_iff F p iU j w v).mp hv).2
  obtain ⟨x, hx⟩ := hs
  have hc : w⁻¹ * v.val * w ∈ (SubgroupFunctor.range (iU ≫ p)).carrier T :=
    SubgroupFunctor.mem_range.mpr ⟨x, hx⟩
  rw [hU] at hc
  change e (w⁻¹ * v.val * w) ∈ blockUnipotentSubgroup _ (twoBlockWeight hab) at hc
  rw [map_mul, map_mul, map_inv, hw] at hc
  change permGL _ τ.symm * e v.val * (permGL _ τ.symm)⁻¹ ∈
    blockUnipotentSubgroup _ (twoBlockWeight hab) at hc
  have hweight (k : Fin n) : 1 - twoBlockWeight hba (τ k) = twoBlockWeight hab k := by
    rw [twoBlockWeight_blockSwap_inv hab hba k]
    omega
  have hc' := (permGL_symm_conj_mem_blockUnipotentSubgroup_iff
    (w := fun k => 1 - twoBlockWeight hba k) hweight (e v.val)).mp hc
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply e.injective
  change e v.val = e 1
  rw [map_one]
  apply Matrix.GeneralLinearGroup.ext
  intro k l
  rcases le_total (twoBlockWeight hba k) (twoBlockWeight hba l) with hkl | hlk
  · exact ht v.val v.property k l hkl
  · exact hc' k l (by dsimp only; omega)

set_option maxHeartbeats 800000 in
/-- When the block radicals have the stated ranges, the block-swap intertwining integral
is the integral directly over the target adelic radical, with its quotient-normalized Haar. -/
theorem intertwiningIntegral_blockSwap
    {P U V : GroupScheme (Spec (CommRingCat.of F))}
    {p : P ⟶ GLG} (iU : U ⟶ P) (j : V ⟶ GLG)
    [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
    [IsAffine V.X.left] [IsClosedImmersion j.hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F GLG)} (hK : IsIwasawaCompact p K) (hba : b + a = n)
    (hU : SubgroupFunctor.range (iU ≫ p) =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hab))
    (hV : SubgroupFunctor.range j =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hba))
    (φ : AdelicGroupPoints F GLG → ℂ) (lam : ComplexCharacterParameter F P)
    (g : AdelicGroupPoints F GLG) :
    letI : IsClosed (AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range j) :
      Set (AdelicGroupPoints F GLG)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F GLG j
    hK.intertwiningIntegral iU j (blockSwapPoint (F := F) hab) φ lam g =
      ∫ v : AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range j),
        hK.parameterTwist φ lam ((innerAdelicPoint F GLG (blockSwapPoint (F := F) hab))⁻¹ *
          v.val * g)
        ∂AdelicSubgroupPoints.normalizedHaarMeasure F GLG (SubgroupFunctor.range j) := by
  let : IsClosed (AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range j) :
    Set (AdelicGroupPoints F GLG)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F GLG j
  let w := innerAdelicPoint F GLG (blockSwapPoint (F := F) hab)
  let Γ := intertwiningRationalSubgroup F p iU j w
  let haarV := AdelicSubgroupPoints.normalizedHaarMeasure F GLG (SubgroupFunctor.range j)
  have hΓ : Γ = ⊥ := intertwiningRationalSubgroup_blockSwap_eq_bot hab p iU j hba hU hV
  have hΓmem (x : AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range j))
      (hx : x ∈ Γ) : x = 1 := by
    rw [hΓ] at hx
    exact Subgroup.mem_bot.mp hx
  have htrivial (d : Γ) : d = 1 :=
    Subtype.ext (hΓmem d.val d.property)
  have hinj : Function.Injective (LeftCosetSpace.mk Γ) := by
    intro x y heq
    have h := (LeftCosetSpace.mk_eq_mk_iff Γ x y).mp heq
    rw [hΓ, Subgroup.mem_bot, mul_inv_eq_one] at h
    exact h.symm
  have hmk : MeasurableEmbedding (LeftCosetSpace.mk Γ) := by
    refine ⟨hinj, LeftCosetSpace.measurable_mk Γ, ?_⟩
    intro s hs
    change MeasurableSet ((LeftCosetSpace.mk Γ) ⁻¹' (LeftCosetSpace.mk Γ '' s))
    rwa [Set.preimage_image_eq _ hinj]
  have hfd : IsFundamentalDomain Γ Set.univ haarV := by
    apply IsFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet
    exact fun _ => ⟨1, Set.mem_univ _, fun d _ => htrivial d⟩
  let : SMulInvariantMeasure Γ
      (AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range j)) haarV := by
    constructor
    intro d s _
    simp only [htrivial d, one_smul, Set.preimage_id']
  have hm : intertwiningMeasure F p iU j w = Measure.map (LeftCosetSpace.mk Γ) haarV := by
    change LeftCosetSpace.discreteQuotientMeasure Γ
      (isDiscrete_intertwiningRationalSubgroup F p iU j w) haarV = _
    rw [LeftCosetSpace.discreteQuotientMeasure_eq Γ _ haarV hfd,
      LeftCosetSpace.quotientMeasure, Measure.restrict_univ]
  rw [IsIwasawaCompact.intertwiningIntegral, hm, hmk.integral_map]
  congr 1
  funext v
  have hv : Quotient.out (LeftCosetSpace.mk Γ v) = v :=
    hinj (Quotient.out_eq _)
  change hK.parameterTwist φ lam (w⁻¹ * (Quotient.out (LeftCosetSpace.mk Γ v)).val * g) = _
  rw [hv]

end Langlands.Global.GeneralLinearResidual
