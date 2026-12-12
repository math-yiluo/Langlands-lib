import Langlands.Global.GeneralLinearResidualBlockSwapLineContinuation
import Langlands.Global.AdelicIntertwiningIntegrability
import Langlands.Global.AdelicIntertwiningFiniteSpanProof
import Langlands.Global.GeneralLinearResidualBlockSwapMatrixIntegral
import Langlands.Global.FiniteAdelicGL.RestrictedProduct
import Langlands.Global.GeneralLinearStandardFamilyBlockCharacters
import Langlands.Global.AdelicIntertwiningStandardizationProof

/-! # The two-block swap at every adelic point

For a cuspidal-pair section on `GL_{r+t+2}` and the ordinary two-block swap:

* `IsIntegralOutside S g`: the adelic point `g` lies in `GL_n(𝒪_v)` at every finite place
  `v ∉ S`; finitely many points are integral outside a common finite set
  (`exists_isIntegralOutside`).
* `integrable_blockSwapMatrixIntegrand_of_integrable`: integrability of the block-swap
  intertwining integrand on its quotient gives integrability of its matrix expression for the
  rectangle measure.
* `exists_integrable_blockSwapTwistedKernel_of_any`: on a right half-plane of the line `z λ₁`
  the twisted kernel `Y ↦ φ_z(w u'(Y) g)` is integrable at every adelic point `g`.
* `blockSwapIntertwiningOperatorOnLine_eq_exp_mul` compares the ordinary intertwining operator
  in the target untwisted model with the block-swap integral at every adelic point.
* `exists_finiteDimensional_blockSwapIntertwiningLineSpan` gives a right half-plane on which
  the values of the ordinary intertwining operator span a finite-dimensional space.
* `exists_meromorphic_blockSwapStandardIntegral_of_any`: at every adelic point `g` the standard
  block-swap integral on the line `z λ₁` has a meromorphic continuation.

See the paired Markdown. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.GeneralLinear (BlockShape twoBlockWeight twoBlockWeight_inl twoBlockWeight_inr)
open Langlands.Automorphic.GroupSchemeFunctions
open Automorphic (CuspidalOperatorRealization blockSwap)
open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open CuspidalPairEisenstein AdelicBlockParabolic

private theorem blockShapeWeight_twoBlocks_rankCast {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = d) (x : Fin d) :
    blockShapeWeight ((Shahidi.twoBlocks a b ha hb).rankCast hab) x = twoBlockWeight hab x - 1 := by
  let B := (Shahidi.twoBlocks a b ha hb).rankCast hab
  let e := finSumFinEquiv.trans (finCongr hab)
  have h₀ (i : Fin a) : B.index (0 : Fin 2) i = e (Sum.inl i) := by
    apply Fin.ext
    change ((Shahidi.twoBlocks a b ha hb).index (0 : Fin 2) i).val = i.val
    rw [Shahidi.twoBlocks_index_first]
    rfl
  have h₁ (i : Fin b) : B.index (1 : Fin 2) i = e (Sum.inr i) := by
    apply Fin.ext
    change ((Shahidi.twoBlocks a b ha hb).index (1 : Fin 2) i).val = a + i.val
    rw [Shahidi.twoBlocks_index_second]
    rfl
  obtain ⟨i, rfl⟩ := e.surjective x
  rcases i with i | i
  · rw [twoBlockWeight_inl, ← h₀ i, blockShapeWeight_index]
    simp
  · rw [twoBlockWeight_inr, ← h₁ i, blockShapeWeight_index]
    simp
    rfl

section MatrixTransfer

open MeasureTheory
open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F] {a b n : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

private local instance : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance : Smooth (GLG).X.hom := smoothStatement (Fin n) (CommRingCat.of F)

private local instance (k m : ℕ) : MeasurableSpace (Matrix (Fin k) (Fin m) (Adeles F)) := borel _

private local instance (k m : ℕ) : BorelSpace (Matrix (Fin k) (Fin m) (Adeles F)) := ⟨rfl⟩

set_option maxHeartbeats 600000 in
private theorem integrable_rectangle_of_normalizedHaar (h : a + b = n)
    (V : SubgroupFunctor GLG)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F GLG V : Set (AdelicGroupPoints F GLG))]
    (hV : V = GeneralLinearBlockUnipotent.subgroup F h) (f : AdelicGroupPoints F GLG → ℂ)
    (hf : Integrable (fun v : AdelicSubgroupPoints.adelicPoints F GLG V => f v.val)
      (AdelicSubgroupPoints.normalizedHaarMeasure F GLG V)) :
    Integrable (fun X => f (((GeneralLinearBlockUnipotent.adelicCoordinates F h).symm
        (Multiplicative.ofAdd X)).val)) (rectangleMeasure F a b) := by
  subst V
  subst n
  let e := (RankinSelbergGlobal.Unfolding.rectHomeomorph F a b).toMeasurableEquiv
  let haar := GeneralLinearBlockUnipotent.normalizedBlockHaarMeasure F (rfl : a + b = a + b)
  rw [RankinSelbergGlobal.Unfolding.rectangleMeasure_eq_map' F a b]
  change Integrable _ (Measure.map e haar)
  refine (integrable_map_equiv e _).mpr ?_
  change Integrable (fun v => f (e.symm (e v)).val) haar
  simp only [MeasurableEquiv.symm_apply_apply]
  exact hf

set_option maxHeartbeats 800000 in
/-- If the block-swap intertwining integrand is integrable on the quotient by the rational
intersection, then its expression in matrix coordinates is integrable for the rectangle
measure. -/
theorem integrable_blockSwapMatrixIntegrand_of_integrable (hab : a + b = n)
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
    (g : AdelicGroupPoints F GLG)
    (hint : Integrable (hK.intertwiningIntegrand iU j (blockSwapPoint (F := F) hab) φ lam g)
      (intertwiningMeasure F p iU j (innerAdelicPoint F GLG (blockSwapPoint (F := F) hab)))) :
    Integrable (blockSwapMatrixIntegrand hab hK hba φ lam g) (rectangleMeasure F b a) := by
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
  change Integrable _ (intertwiningMeasure F p iU j w) at hint
  rw [hm, hmk.integrable_map_iff] at hint
  have h₁ : Integrable (fun v : AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range j) =>
      hK.parameterTwist φ lam (w⁻¹ * v.val * g)) haarV := by
    refine hint.congr (Filter.Eventually.of_forall fun v => ?_)
    have hv : Quotient.out (LeftCosetSpace.mk Γ v) = v :=
      hinj (Quotient.out_eq _)
    change hK.parameterTwist φ lam (w⁻¹ * (Quotient.out (LeftCosetSpace.mk Γ v)).val * g) = _
    rw [hv]
  exact integrable_rectangle_of_normalizedHaar hba (SubgroupFunctor.range j) hV
    (fun v => hK.parameterTwist φ lam (w⁻¹ * v * g)) h₁

end MatrixTransfer


section IntegralOutside

variable {F : Type u} [Field F] [NumberField F] {n : ℕ}

/-- An adelic point `g` of `GL_n` is integral outside the finite set `S` of finite places if its
component `g_v` lies in `GL_n(𝒪_v)` at every finite place `v ∉ S`. -/
def IsIntegralOutside (S : Finset (FinitePlace F)) (g : AdelicGL F n) : Prop :=
  ∀ v ∉ S, Oneplace.comp F n v g ∈ FiniteAdelicGL.localIntegral F n v

theorem IsIntegralOutside.mono {S S' : Finset (FinitePlace F)} (hSS' : S ⊆ S')
    {g : AdelicGL F n} (hg : IsIntegralOutside S g) : IsIntegralOutside S' g :=
  fun v hv => hg v fun h => hv (hSS' h)

/-- A point of the standard maximal compact subgroup is integral outside every finite set. -/
theorem isIntegralOutside_of_mem_standardCompact (S : Finset (FinitePlace F))
    {k : AdelicGL F n} (hk : k ∈ PrimitiveAdelicHeight.standardCompact F n) :
    IsIntegralOutside S k :=
  fun v _ => Oneplace.comp_mem_localIntegral_of_mem_standardCompact v hk

/-- Finitely many adelic points of `GL_n` are integral outside a common finite set of finite
places containing a given one. -/
theorem exists_isIntegralOutside {J : Type*} [Finite J] (S : Finset (FinitePlace F))
    (x : J → AdelicGL F n) :
    ∃ S' : Finset (FinitePlace F), S ⊆ S' ∧ ∀ i, IsIntegralOutside S' (x i) := by
  have h (i : J) : {v : FinitePlace F |
      Oneplace.comp F n v (x i) ∉ FiniteAdelicGL.localIntegral F n v}.Finite :=
    Filter.eventually_cofinite.mp
      (FiniteAdelicGL.eventually_localIntegral F n (AdelicGL.finite F n (x i)))
  have hU := Set.finite_iUnion h
  classical
  refine ⟨S ∪ hU.toFinset, Finset.subset_union_left, fun i v hv => ?_⟩
  by_contra hc
  exact hv (Finset.mem_union_right _ (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, hc⟩)))

end IntegralOutside


variable (F : Type u) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "P" => blockParabolicScheme (Fin N) 𝕜 (blockShapeWeight B)
local notation "Q" => blockParabolicScheme (Fin N) 𝕜 (blockShapeWeight C)
local notation "p" => blockParabolicHom (Fin N) 𝕜 (blockShapeWeight B)
local notation "q" => blockParabolicHom (Fin N) 𝕜 (blockShapeWeight C)
local notation "w" => blockSwapPoint (F := F) (hab_blockSwap r t)
local notation "l'" => blockLeviInclusion F C
local notation "iV" => blockUnipotentInclusion F C
local notation "π'" => blockLimitHom (Fin N) 𝕜 (blockShapeWeight C)
local notation "D" => blockRootData F B

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) 𝕜).X.left :=
  isAffine_groupScheme (Fin d) 𝕜

private local instance (d : ℕ) : IsAffineHom (groupScheme (Fin d) 𝕜).X.hom :=
  isAffineHom_groupScheme (n := Fin d) (R := 𝕜)

private local instance (d : ℕ) : Smooth (groupScheme (Fin d) 𝕜).X.hom :=
  smoothStatement (Fin d) 𝕜

private local instance (d : ℕ) : LocallyOfFiniteType (groupScheme (Fin d) 𝕜).X.hom :=
  inferInstance

private local instance (d : ℕ) (E : BlockShape d) :
    IsAffine (blockParabolicScheme (Fin d) 𝕜 (blockShapeWeight E)).X.left :=
  blockParabolic_isAffine F E

private local instance (d : ℕ) (E : BlockShape d) :
    IsClosedImmersion (blockParabolicHom (Fin d) 𝕜 (blockShapeWeight E)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin d) 𝕜 (blockShapeWeight E)

private local instance (d : ℕ) (v : Fin d → ℤ) :
    IsClosedImmersion (blockUnipotentHom (Fin d) 𝕜 v).hom.hom.left :=
  isClosedSubgroup_blockUnipotentHom (Fin d) 𝕜 v

private local instance (d : ℕ) (v : Fin d → ℤ) :
    IsAffine (blockUnipotentScheme (Fin d) 𝕜 v).X.left :=
  letI : IsAffineHom (blockUnipotentScheme (Fin d) 𝕜 v).X.hom :=
    (isClosedSubgroup_blockUnipotentHom (Fin d) 𝕜 v).isAffineHom
  isAffine_of_isAffineHom (blockUnipotentScheme (Fin d) 𝕜 v).X.hom

private local instance : Mono (D).root.data.i.hom.hom.left := (D).torus_mono
private local instance : Mono (CommGroupScheme.groupHom (D).root.data.f).hom.hom.left :=
  (D).factor_mono
private local instance : Fintype (relativeWeylGroup (D).root.data.i) :=
  @Fintype.ofFinite _ (D).finite_weylGroup

private theorem blockSwap_source_weight (x : Fin N) :
    blockShapeWeight B x = twoBlockWeight (hab_blockSwap r t) x - 1 :=
  blockShapeWeight_twoBlocks_rankCast _ _ _ _

private theorem blockSwap_target_weight (x : Fin N) :
    blockShapeWeight C x = twoBlockWeight (hba_blockSwap r t) x - 1 := by
  let X := Shahidi.twoBlocks (t + 1) (r + 1) (Nat.succ_pos t) (Nat.succ_pos r)
  have hcast : blockSwapTargetShape r t = X.rankCast (hba_blockSwap r t) := rfl
  rw [hcast]
  exact blockShapeWeight_twoBlocks_rankCast _ _ _ _

private theorem blockSwap_same_levi_partition (i j : Fin N) :
    blockShapeWeight B (blockSwap (hab_blockSwap r t) i) =
        blockShapeWeight B (blockSwap (hab_blockSwap r t) j) ↔
      blockShapeWeight C i = blockShapeWeight C j := by
  have h (x : Fin N) :
      twoBlockWeight (hba_blockSwap r t) x =
        1 - twoBlockWeight (hab_blockSwap r t) (blockSwap (hab_blockSwap r t) x) := by
    have he := twoBlockWeight_blockSwap_inv (hab_blockSwap r t) (hba_blockSwap r t)
      (blockSwap (hab_blockSwap r t) x)
    change twoBlockWeight (hba_blockSwap r t)
      ((blockSwap (hab_blockSwap r t)).symm (blockSwap (hab_blockSwap r t) x)) = _ at he
    rwa [Equiv.symm_apply_apply] at he
  rw [blockSwap_source_weight, blockSwap_source_weight, blockSwap_target_weight,
    blockSwap_target_weight, h i, h j]
  omega

omit [NumberField F] in
private theorem blockSwapTargetRadical_range :
    SubgroupFunctor.range (iV ≫ q) =
      SubgroupFunctor.range (blockUnipotentHom (Fin N) 𝕜 (twoBlockWeight (hba_blockSwap r t))) := by
  rw [blockUnipotentInclusion_comp, (isRepresentedBy_blockUnipotent (Fin N) 𝕜 _).2,
    (isRepresentedBy_blockUnipotent (Fin N) 𝕜 _).2]
  apply le_antisymm <;> apply blockUnipotent_le_of_le
  · intro i j hij
    rw [blockSwap_target_weight, blockSwap_target_weight]
    omega
  · intro i j hij
    rw [blockSwap_target_weight, blockSwap_target_weight] at hij
    omega

private def blockSwapLeviConjugation :=
  (blockLeviIsoOfPermutation 𝕜 (blockSwap_same_levi_partition r t)).hom

local notation "cSwap" => blockSwapLeviConjugation F r t

omit [NumberField F] in
private theorem blockSwap_targetRetraction : l' ≫ π' = 𝟙 _ := by
  have hl : l' = blockLeviToParabolic (Fin N) 𝕜 (blockShapeWeight C) := by
    apply (isRepresentedBy_blockParabolic (Fin N) 𝕜 (blockShapeWeight C)).hom_ext
    rw [blockLeviInclusion_comp, blockLeviToParabolic_comp]
  rw [hl]
  exact blockLeviToParabolic_comp_blockLimitHom _ _ _

omit [NumberField F] in
private theorem blockSwap_targetMul_isIso : IsIso (subgroupMultiplication l' iV) :=
  Dynamic.isIso_subgroupMultiplication
    (isRepresentedBy_parabolic_diagonalCocharacter (Fin N) 𝕜 (blockShapeWeight C))
    (isRepresentedBy_centralizer_diagonalCocharacter (Fin N) 𝕜 (blockShapeWeight C))
    (isRepresentedBy_unipotent_diagonalCocharacter (Fin N) 𝕜 (blockShapeWeight C))
    l' iV (blockLeviInclusion_comp F C) (blockUnipotentInclusion_comp F C)

omit [NumberField F] in
private theorem blockSwap_targetRadical_isClosedImmersion :
    IsClosedImmersion (iV ≫ q).hom.hom.left := by
  rw [blockUnipotentInclusion_comp]
  infer_instance

/-- The pairing of the transported line direction `w λ₁` with the target height at `g`. -/
def blockSwapLineTargetHeight (g : AdelicGroupPoints F G) : ℂ :=
  complexParameterPairing F Q
    (weylParameter (blockLeviInclusion F B) cSwap π' (lineParameter F r t))
    ((isIwasawaCompact_blockParabolic F C).height g)

/-- The ordinary two-block intertwining operator in the target untwisted model, at `z λ₁`. -/
def blockSwapIntertwiningOperatorOnLine (φ : AdelicGL F N → ℂ) (z : ℂ) :
    AdelicGroupPoints F G → ℂ :=
  letI := blockSwap_targetRadical_isClosedImmersion F r t
  (isIwasawaCompact_blockParabolic F B).intertwiningOperator (isIwasawaCompact_blockParabolic F C)
    (blockUnipotentInclusion F B) (blockLeviInclusion F B) iV cSwap π' w
    (blockSwapSchemeSection F r t φ) (z • lineParameter F r t)

/-- Removing the target parameter twist from the ordinary block-swap integral gives the
intertwining operator. At each point the twist is the exponential of a linear function of `z`. -/
theorem blockSwapIntertwiningOperatorOnLine_eq_exp_mul
    (φ : AdelicGL F N → ℂ) (z : ℂ) (g : AdelicGroupPoints F G) :
    blockSwapIntertwiningOperatorOnLine F r t φ z g =
      Complex.exp (-(z * blockSwapLineTargetHeight F r t g)) *
        blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
          (z • lineParameter F r t) g := by
  let hKP := isIwasawaCompact_blockParabolic F B
  let hKQ := isIwasawaCompact_blockParabolic F C
  have hclosed := blockSwap_targetRadical_isClosedImmersion F r t
  have hheight : hKQ.heightPower
      (-weylParameter (blockLeviInclusion F B) cSwap π' (z • lineParameter F r t)) g =
      Complex.exp (-(z * blockSwapLineTargetHeight F r t g)) := by
    simp only [IsIwasawaCompact.heightPower, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul, blockSwapLineTargetHeight]
  rw [blockSwapIntertwiningOperatorOnLine, IsIwasawaCompact.intertwiningOperator, hheight,
    blockSwapStandardIntegral]
  congr 1
  exact hKP.intertwiningIntegral_eq_of_range_eq_of_twist hKP
    (blockUnipotentInclusion F B) (blockUnipotentInclusion F B) (iV ≫ q)
    (blockUnipotentHom (Fin N) 𝕜 (twoBlockWeight (hba_blockSwap r t)))
    rfl (blockSwapTargetRadical_range F r t) w (blockSwapSchemeSection F r t φ)
    (z • lineParameter F r t) (z • lineParameter F r t) rfl g

/-- The span of the ordinary two-block intertwining values on the half-plane `σ < Re z`,
in the target untwisted model. -/
def blockSwapIntertwiningLineSpan (φ : AdelicGL F N → ℂ) (σ : ℝ) :
    Submodule ℂ (AdelicGroupPoints F G → ℂ) :=
  Submodule.span ℂ (Set.range fun z : {z : ℂ // σ < z.re} =>
    blockSwapIntertwiningOperatorOnLine F r t φ z.val)

theorem blockSwapIntertwiningOperatorOnLine_mem_span {φ : AdelicGL F N → ℂ} {σ : ℝ}
    {z : ℂ} (hz : σ < z.re) :
    blockSwapIntertwiningOperatorOnLine F r t φ z ∈ blockSwapIntertwiningLineSpan F r t φ σ :=
  Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩

theorem blockSwapIntertwiningLineSpan_anti (φ : AdelicGL F N → ℂ) {σ τ : ℝ} (h : σ ≤ τ) :
    blockSwapIntertwiningLineSpan F r t φ τ ≤ blockSwapIntertwiningLineSpan F r t φ σ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  exact blockSwapIntertwiningOperatorOnLine_mem_span F r t (h.trans_lt hz)

set_option maxHeartbeats 1500000 in
/-- The ordinary two-block intertwining values of a cuspidal-pair section span a
finite-dimensional space on a sufficiently far right half-plane of the line `z λ₁`. -/
theorem exists_finiteDimensional_blockSwapIntertwiningLineSpan
    [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}
    {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) :
    ∃ σ : ℝ, FiniteDimensional ℂ (blockSwapIntertwiningLineSpan F r t φ σ) := by
  have hG := isConnectedReductive_generalLinear F (Fin N)
  have hs := hG.smoothDimension_spec
  have hcalc := adelicDifferentialCommutator_of_smooth F G hs
  have hrho : IsClosedSubgroup (MatrixRepresentation.standard (Fin N) 𝕜) := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hw : IsWeylConjugation p (blockLeviInclusion F B) q l' w cSwap :=
    isWeylConjugation_of_blockPermutation F B C (blockSwap_same_levi_partition r t)
  have hclosed := blockSwap_targetRadical_isClosedImmersion F r t
  obtain ⟨k, ψ, _, R, hR⟩ := intertwiningFiniteSpan F G P _ _ Q _ _ _ p
    (blockUnipotentInclusion F B) (blockLeviInclusion F B) _ (D).root (D).splitComponent
    (D).splitTorus q iV l' π' w cSwap hG
    (blockUnipotentInclusion_isLeviGeometricUnipotentRadical F B)
    (blockParabolic_isParabolicSubgroup F C)
    (blockUnipotentInclusion_isLeviGeometricUnipotentRadical F C)
    (blockLeviInclusion_isRationalLeviSubgroup F C) (blockSwap_targetMul_isIso F r t)
    (blockSwap_targetRetraction F r t) hw _
    (isIwasawaCompact_blockParabolic F B) (isIwasawaCompact_blockParabolic F C)
    (MatrixRepresentation.standard (Fin N) 𝕜) hs hcalc (blockSwapSchemeSection F r t φ)
    (standardCompactPoints_isMaximalCompact F N) hrho
    (isAutomorphicFunctionOn_of_isSection hφ hs hcalc)
  obtain ⟨σ, hσ⟩ := exists_isRegularParameter_lineParameter F r t R
  let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ψ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range ψ)
  have hle : blockSwapIntertwiningLineSpan F r t φ σ ≤ Submodule.span ℂ (Set.range ψ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    exact hR _ (hσ z hz)
  exact ⟨σ, FiniteDimensional.of_injective _ (Submodule.inclusion_injective hle)⟩

set_option maxHeartbeats 1500000 in
/-- At every adelic point `g` of `GL_{r+t+2}`, the ordinary two-block integral of a
cuspidal-pair section has meromorphic continuation on the line `z λ₁`. -/
theorem exists_meromorphic_blockSwapStandardIntegral_of_any
    [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}
    {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) :
    ∃ σ : ℝ, ∀ g : AdelicGroupPoints F G, ∃ Mline : ℂ → ℂ, Meromorphic Mline ∧
      ∀ z : ℂ, σ < z.re →
        Mline z = blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
          (z • lineParameter F r t) g := by
  have hG := isConnectedReductive_generalLinear F (Fin N)
  have hs := hG.smoothDimension_spec
  have hcalc := adelicDifferentialCommutator_of_smooth F G hs
  have hrho : IsClosedSubgroup (MatrixRepresentation.standard (Fin N) 𝕜) := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hw : IsWeylConjugation p (blockLeviInclusion F B) q l' w cSwap :=
    isWeylConjugation_of_blockPermutation F B C (blockSwap_same_levi_partition r t)
  have hclosed := blockSwap_targetRadical_isClosedImmersion F r t
  let hKP := isIwasawaCompact_blockParabolic F B
  let hKQ := isIwasawaCompact_blockParabolic F C
  have hline : IsTransverseRegularParameterLine (D).root (D).splitComponent (D).splitTorus
      (lineParameter F r t) :=
    ⟨fun β hβ => rootFunctional_lineParameter_ne_zero F r t hβ,
      exists_isRegularParameter_lineParameter F r t⟩
  obtain ⟨σ, hσ⟩ := exists_meromorphic_intertwiningOperator_on_line (D).root
    (D).splitComponent (D).splitTorus q iV l' π' w cSwap hG
    (blockUnipotentInclusion_isLeviGeometricUnipotentRadical F B)
    (blockParabolic_isParabolicSubgroup F C)
    (blockUnipotentInclusion_isLeviGeometricUnipotentRadical F C)
    (blockLeviInclusion_isRationalLeviSubgroup F C) (blockSwap_targetMul_isIso F r t)
    (blockSwap_targetRetraction F r t) hw hKP hKQ
    (MatrixRepresentation.standard (Fin N) 𝕜) hs hcalc (blockSwapSchemeSection F r t φ)
    (standardCompactPoints_isMaximalCompact F N) hrho
    (isAutomorphicFunctionOn_of_isSection hφ hs hcalc) (lineParameter F r t) hline
  refine ⟨σ, fun g => ?_⟩
  obtain ⟨Mline, hM, hEq⟩ := hσ g
  let cst := blockSwapLineTargetHeight F r t g
  refine ⟨fun z => Mline z * Complex.exp (z * cst), fun x => (hM x).mul
    (analyticAt_id.mul analyticAt_const).cexp'.meromorphicAt,
    fun z hz => ?_⟩
  have heq : Mline z = blockSwapIntertwiningOperatorOnLine F r t φ z g := hEq z hz
  change Mline z * Complex.exp (z * blockSwapLineTargetHeight F r t g) = _
  rw [heq, blockSwapIntertwiningOperatorOnLine_eq_exp_mul, mul_right_comm,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private local instance blockSwapGeneralMatMeasurable :
    MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) := borel _

private local instance blockSwapGeneralMatBorel :
    BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) := ⟨rfl⟩

set_option maxHeartbeats 1500000 in
/-- On a right half-plane of the line `z λ₁`, the ordinary twisted kernel `Y ↦ φ_z(w u'(Y) g)`
of a cuspidal-pair section is integrable for the rectangle measure at every adelic point `g`. -/
theorem exists_integrable_blockSwapTwistedKernel_of_any
    [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}
    {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) :
    ∃ σ : ℝ, ∀ z : ℂ, σ < z.re → ∀ g : AdelicGroupPoints F G,
      MeasureTheory.Integrable
        (blockSwapTwistedKernel φ z (GeneralLinearGroupPoints.adelicHomeomorph F N g))
        (RankinSelbergGlobal.rectangleMeasure F (t + 1) (r + 1)) := by
  have hG := isConnectedReductive_generalLinear F (Fin N)
  have hs := hG.smoothDimension_spec
  have hcalc := adelicDifferentialCommutator_of_smooth F G hs
  have hrho : IsClosedSubgroup (MatrixRepresentation.standard (Fin N) 𝕜) := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let c := (blockLeviIsoOfPermutation 𝕜 (blockSwap_same_levi_partition r t)).hom
  have hw : IsWeylConjugation p (blockLeviInclusion F B) q l' w c :=
    isWeylConjugation_of_blockPermutation F B C (blockSwap_same_levi_partition r t)
  have hmul := Dynamic.isIso_subgroupMultiplication
    (isRepresentedBy_parabolic_diagonalCocharacter (Fin N) 𝕜 (blockShapeWeight C))
    (isRepresentedBy_centralizer_diagonalCocharacter (Fin N) 𝕜 (blockShapeWeight C))
    (isRepresentedBy_unipotent_diagonalCocharacter (Fin N) 𝕜 (blockShapeWeight C))
    l' iV (blockLeviInclusion_comp F C) (blockUnipotentInclusion_comp F C)
  have hclosed : IsClosedImmersion (iV ≫ q).hom.hom.left := by
    rw [blockUnipotentInclusion_comp]
    infer_instance
  let hKP := isIwasawaCompact_blockParabolic F B
  have hline : IsTransverseRegularParameterLine (D).root (D).splitComponent (D).splitTorus
      (lineParameter F r t) :=
    ⟨fun β hβ => rootFunctional_lineParameter_ne_zero F r t hβ,
      exists_isRegularParameter_lineParameter F r t⟩
  obtain ⟨R, hR⟩ := intertwiningIntegrability F G _ _ _ Q _ _ _ p
    (blockUnipotentInclusion F B) (blockLeviInclusion F B) _ (D).root (D).splitComponent
    (D).splitTorus q iV l' w c hG
    (blockUnipotentInclusion_isLeviGeometricUnipotentRadical F B)
    (blockParabolic_isParabolicSubgroup F C)
    (blockUnipotentInclusion_isLeviGeometricUnipotentRadical F C)
    (blockLeviInclusion_isRationalLeviSubgroup F C) hmul hw _ hKP
    (MatrixRepresentation.standard (Fin N) 𝕜) hs hcalc (blockSwapSchemeSection F r t φ)
    (standardCompactPoints_isMaximalCompact F N) hrho
    (isAutomorphicFunctionOn_of_isSection hφ hs hcalc)
  obtain ⟨σ, hσ⟩ := hline.2 R
  refine ⟨σ, fun z hz g => ?_⟩
  have hV : SubgroupFunctor.range (iV ≫ q) =
      blockUnipotent (Fin N) 𝕜 (twoBlockWeight (hba_blockSwap r t)) :=
    (blockSwapTargetRadical_range F r t).trans
      (isRepresentedBy_blockUnipotent (n := Fin N) (R := 𝕜)
        (e := twoBlockWeight (hba_blockSwap r t))).2
  have h := integrable_blockSwapMatrixIntegrand_of_integrable (hab_blockSwap r t)
    (blockUnipotentInclusion F B) (iV ≫ q) hKP (hba_blockSwap r t)
    range_blockUnipotentInclusion_comp hV (blockSwapSchemeSection F r t φ)
    (z • lineParameter F r t) g (hR _ (hσ z hz) g)
  exact h.congr (Filter.Eventually.of_forall fun Y =>
    blockSwapMatrixIntegrand_eq_blockSwapTwistedKernel φ z g Y)

section StandardFamily

open GeneralLinearStandardFamily (family blockIndex parabolicIso parabolicIso_hom_comp
  leviIso leviIso_hom_comp range_iU_comp_p_blockIndex isIwasawaCompact_p_blockIndex)

local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C

private local instance : IsAffineHom (G).X.hom :=
  isAffineHom_groupScheme (n := Fin N) (R := 𝕜)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The direction of the two-block spectral line in the standard parabolic family. -/
def blockSwapLineFamilyParameter : ComplexCharacterParameter F ((fam).P I) :=
  parameterRestrict (parabolicIso F B).hom (lineParameter F r t)

omit [NumberField F] in
private theorem leviIso_comp_blockLeviInclusion (E : BlockShape N) :
    (leviIso F E).hom ≫ blockLeviInclusion F E =
      (fam).l (blockIndex F N E) ≫ (parabolicIso F E).hom := by
  let e := blockParabolicHom (Fin N) 𝕜 (blockShapeWeight E)
  let : Mono e.hom.hom := Over.mono_of_mono_left _
  let : Mono e := (Grp.forget _).mono_of_mono_map (f := e) (by change Mono e.hom.hom; infer_instance)
  apply (cancel_mono e).mp
  simp only [e, Category.assoc, parabolicIso_hom_comp, leviIso_hom_comp]

omit [NumberField F] in
private theorem blockIndex_radical_range (E : BlockShape N) :
    SubgroupFunctor.range
        (blockUnipotentInclusion F E ≫ blockParabolicHom (Fin N) 𝕜 (blockShapeWeight E)) =
      SubgroupFunctor.range ((fam).iU (blockIndex F N E) ≫ (fam).p (blockIndex F N E)) := by
  rw [range_iU_comp_p_blockIndex, blockUnipotentInclusion_comp,
    (isRepresentedBy_blockUnipotent (Fin N) 𝕜 _).2, blockUnipotent_blockShapeWeight]

set_option maxHeartbeats 1500000 in
/-- The two-block line operator is the ordinary Weyl operator of the standard
parabolic family for the block-swap point and the transported parameter. -/
theorem exists_blockSwapIntertwiningOperatorOnLine_eq_family :
    ∃ (c : (fam).M J ⟶ (fam).M I) (ret : (fam).P J ⟶ (fam).M J),
      IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) w c ∧
      (fam).l J ≫ ret = 𝟙 ((fam).M J) ∧
      ∀ (φ : AdelicGL F N → ℂ) (z : ℂ),
        (isIwasawaCompact_p_blockIndex F N B).intertwiningOperator
          (isIwasawaCompact_p_blockIndex F N C) ((fam).iU I) ((fam).l I) ((fam).iU J)
          c ret w (blockSwapSchemeSection F r t φ) (z • blockSwapLineFamilyParameter F r t) =
        blockSwapIntertwiningOperatorOnLine F r t φ z := by
  let eI := parabolicIso F B
  let eJ := parabolicIso F C
  let kI := leviIso F B
  let kJ := leviIso F C
  let c := kJ.hom ≫ cSwap ≫ kI.inv
  let ret := eJ.hom ≫ π' ≫ kJ.inv
  have hw : IsWeylConjugation p (blockLeviInclusion F B) q l' w cSwap :=
    isWeylConjugation_of_blockPermutation F B C (blockSwap_same_levi_partition r t)
  let : IsIso cSwap := hw.isIso
  refine ⟨c, ret, ⟨by dsimp only [c]; infer_instance, ?_⟩, ?_, ?_⟩
  · rw [← leviIso_hom_comp F B, ← Category.assoc ((fam).l J), ← leviIso_hom_comp F C]
    simp only [c, kI, kJ, Category.assoc, Iso.inv_hom_id_assoc, hw.comp_eq]
  · change (fam).l J ≫ eJ.hom ≫ π' ≫ kJ.inv = 𝟙 ((fam).M J)
    rw [← Category.assoc ((fam).l J), ← leviIso_comp_blockLeviInclusion F r t C]
    simp only [kJ, Category.assoc, ← Category.assoc l' π', blockSwap_targetRetraction F r t,
      Category.id_comp, Iso.hom_inv_id]
  · intro φ z
    have hI : kI.inv ≫ (fam).l I ≫ eI.hom = blockLeviInclusion F B := by
      rw [← leviIso_comp_blockLeviInclusion F r t B]
      exact Iso.inv_hom_id_assoc kI _
    have hW : ret ≫ c ≫ (fam).l I ≫ eI.hom =
        eJ.hom ≫ π' ≫ cSwap ≫ blockLeviInclusion F B := by
      simp only [ret, c, Category.assoc, Iso.inv_hom_id_assoc, hI]
    have hclosed := blockSwap_targetRadical_isClosedImmersion F r t
    funext g
    rw [blockSwapIntertwiningOperatorOnLine, blockSwapLineFamilyParameter, ← map_smul]
    exact ((isIwasawaCompact_blockParabolic F B).intertwiningOperator_eq_of_transport
      (isIwasawaCompact_blockParabolic F C)
      (isIwasawaCompact_p_blockIndex F N B) (isIwasawaCompact_p_blockIndex F N C)
      (blockUnipotentInclusion F B) (blockLeviInclusion F B) iV cSwap π'
      ((fam).iU I) ((fam).l I) ((fam).iU J) c ret
      eI.hom (parabolicIso_hom_comp F B) eJ.hom (parabolicIso_hom_comp F C)
      (blockIndex_radical_range F r t B) (blockIndex_radical_range F r t C) hW
      w (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g).symm

end StandardFamily

end Langlands.Global.GeneralLinearResidual
