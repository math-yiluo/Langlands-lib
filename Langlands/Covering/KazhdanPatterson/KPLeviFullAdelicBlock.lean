import Langlands.Covering.KazhdanPatterson.KPLeviTamePlaceLift

/-! # Adelic block lifts from the tame place maps -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Filter IsDedekindDomain NumberField KTheory GeneralLinear WeilHilbertSymbol
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "V" => NumberFieldPlace K
local notation "S" X:arg w:arg => (KPTraceCoverData.datum X).localCocycle w
local notation "E" X:arg => (KPTraceCoverData.datum X).cocycle
variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

/-- Restricted product of the level-preserving place block lifts. -/
def fullRestrictedBlock (i : Fin B.length) :
    (X i).datum.RestrictedLocalCovers →* C.datum.RestrictedLocalCovers where
  toFun x := ⟨fun v => C.tamePlaceBlock B X hr v i (x v), by
    filter_upwards [x.eventually, eventually_kpNumberFieldTamePlaces (K := K) n] with v hx hv
    exact C.tamePlaceBlock_level B X hr v i hv _ hx⟩
  map_one' := by apply RestrictedProduct.ext; intro v; exact map_one (C.tamePlaceBlock B X hr v i)
  map_mul' _ _ := by apply RestrictedProduct.ext; intro v; exact map_mul (C.tamePlaceBlock B X hr v i) _ _

theorem fullRestrictedBlock_eq (i : Fin B.length) (x : (X i).powerFamilies) :
    C.fullRestrictedBlock B X hr i x.val = C.restrictedBlockInclusion B X hr i x := by
  apply RestrictedProduct.ext
  exact fun v => C.tamePlaceBlock_eq B X hr v i _ (x.property v)

theorem continuous_fullRestrictedBlock (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    Continuous (C.fullRestrictedBlock B X hr i) := by
  let := C.topology
  let := (X i).topology
  let := C.group
  let := (X i).group
  let P : Subgroup (X i).datum.RestrictedLocalCovers := ⊤
  have h : Continuous ((C.fullRestrictedBlock B X hr i).comp P.subtype) := by
    refine continuous_restrictedHom_of_levels (X i).datum.liftedLevel C.datum.liftedLevel
      (X i).levels C.levels P _ ?_ ?_
    · intro v
      exact (C.continuous_tamePlaceBlock B X hr v i).comp
        ((RestrictedProduct.continuous_eval v).comp continuous_subtype_val)
    · filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n] with v hv x hx
      exact C.tamePlaceBlock_level B X hr v i hv _ hx
  exact h.comp (continuous_id.subtype_mk fun x => (show x ∈ P from Subgroup.mem_top _))

theorem ker_coverMap_le_fullRestrictedBlock (i : Fin B.length) : (X i).datum.coverMap.ker ≤
    (C.datum.coverMap.comp (C.fullRestrictedBlock B X hr i)).ker := by
  intro x hx
  have h := (((X i).datum.mem_ker_coverMap_iff x).mp hx).1
  let y : (X i).powerFamilies := ⟨x,fun v => by rw [h v]; exact one_mem _⟩
  change C.fullRestrictedBlock B X hr i y.val ∈ C.datum.coverMap.ker
  rw [fullRestrictedBlock_eq]
  exact C.restrictedBlockInclusion_mem_ker B X hr i y hx

/-- The descended block homomorphism before the rational splitting correction. -/
def fullAdelicBlock (i : Fin B.length) : (E (X i)).Extension →* (E C).Extension :=
  (X i).datum.coverMap.liftOfSurjective (X i).datum.coverMap_surjective
    ⟨_,C.ker_coverMap_le_fullRestrictedBlock B X hr i⟩

@[simp] theorem fullAdelicBlock_coverMap (i : Fin B.length)
    (x : (X i).datum.RestrictedLocalCovers) :
    C.fullAdelicBlock B X hr i ((X i).datum.coverMap x) =
      C.datum.coverMap (C.fullRestrictedBlock B X hr i x) :=
  (X i).datum.coverMap.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (X i).datum.coverMap_surjective)
    ⟨_,C.ker_coverMap_le_fullRestrictedBlock B X hr i⟩ x

@[simp] theorem fullAdelicBlock_right (i : Fin B.length) (x : (E (X i)).Extension) (v : V) :
    (C.fullAdelicBlock B X hr i x).right v = ambientBlock B i (x.right v) := by
  obtain ⟨y,rfl⟩ := (X i).datum.coverMap_surjective x
  rw [fullAdelicBlock_coverMap]
  exact C.tamePlaceBlock_right B X hr v i (y v)

theorem fullAdelicBlock_eq (i : Fin B.length) (x : (X i).adelicPower) :
    C.fullAdelicBlock B X hr i x.val = C.adelicBlockInclusion B X hr i x := by
  obtain ⟨y,rfl⟩ := (X i).powerCoverMap_surjective x
  rw [adelicBlockInclusion_powerCoverMap,← fullRestrictedBlock_eq,← fullAdelicBlock_coverMap]
  rfl

theorem continuous_fullAdelicBlock (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    Continuous (C.fullAdelicBlock B X hr i) := by
  let := C.topology
  let := (X i).topology
  let := C.group
  let := (X i).group
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  apply ((X i).datum.coverMap_isOpenQuotientMap (X i).levels).continuous_comp_iff.mp
  exact ((C.datum.coverMap_isOpenQuotientMap C.levels).continuous.comp
    (C.continuous_fullRestrictedBlock B X hr i)).congr fun x =>
      (C.fullAdelicBlock_coverMap B X hr i x).symm

theorem fullAdelicBlock_localEmbedding [DecidableEq (NumberFieldPlace K)]
    (i : Fin B.length) (v : V) (x : (S (X i) v).Extension) :
    C.fullAdelicBlock B X hr i ((X i).datum.localEmbedding v x) =
      C.datum.localEmbedding v (C.tamePlaceBlock B X hr v i x) := by
  refine (C.fullAdelicBlock_coverMap B X hr i
    (RestrictedProduct.mulSingle (X i).datum.liftedLevel v x)).trans (congrArg C.datum.coverMap ?_)
  apply RestrictedProduct.ext
  intro w
  change C.tamePlaceBlock B X hr w i (RestrictedProduct.mulSingle (X i).datum.liftedLevel v x w) =
    RestrictedProduct.mulSingle C.datum.liftedLevel v (C.tamePlaceBlock B X hr v i x) w
  by_cases h : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same,RestrictedProduct.mulSingle_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,RestrictedProduct.mulSingle_eq_of_ne _ _ h,map_one]

end Langlands.KazhdanPatterson.KPTraceCoverData
