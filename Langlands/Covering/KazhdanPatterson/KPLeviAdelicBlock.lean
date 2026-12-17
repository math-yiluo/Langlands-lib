import Langlands.Covering.KazhdanPatterson.KPLeviRestrictedBlock

/-! # Adelic covering block inclusions on the power subgroup -/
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

/-- The adelic cover restricted to elements with power determinant at every place. -/
def adelicPower : Subgroup (E C).Extension where
  carrier := {x | ∀ v, x.right v ∈ determinantPowerSubgroup n r (placeCompletion K v)}
  one_mem' _ := one_mem _
  mul_mem' hx hy v := mul_mem (hx v) (hy v)
  inv_mem' hx v := inv_mem (hx v)

/-- Multiplication of the central coordinates on the power subgroup. -/
def powerCoverMap : C.powerFamilies →* C.adelicPower :=
  (C.datum.coverMap.comp C.powerFamilies.subtype).codRestrict _ fun x => x.property

theorem powerCoverMap_surjective : Function.Surjective C.powerCoverMap := by
  intro x
  obtain ⟨y,hy⟩ := C.datum.coverMap_surjective x.val
  have h : C.datum.coverMap y ∈ C.adelicPower := hy.symm ▸ x.property
  exact ⟨⟨y,h⟩,Subtype.ext hy⟩

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

theorem ker_powerCoverMap_le (i : Fin B.length) : (X i).powerCoverMap.ker ≤
    (C.datum.coverMap.comp (C.restrictedBlockInclusion B X hr i)).ker := by
  intro x hx
  exact C.restrictedBlockInclusion_mem_ker B X hr i x (congrArg Subtype.val
    (show (X i).powerCoverMap x = 1 from hx))

/-- The block homomorphism on the power subgroup of the adelic cover. -/
def adelicBlockInclusion (i : Fin B.length) : (X i).adelicPower →* (E C).Extension :=
  (X i).powerCoverMap.liftOfSurjective (X i).powerCoverMap_surjective
    ⟨_,C.ker_powerCoverMap_le B X hr i⟩

@[simp] theorem adelicBlockInclusion_powerCoverMap (i : Fin B.length)
    (x : (X i).powerFamilies) :
    C.adelicBlockInclusion B X hr i ((X i).powerCoverMap x) =
      C.datum.coverMap (C.restrictedBlockInclusion B X hr i x) :=
  (X i).powerCoverMap.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (X i).powerCoverMap_surjective)
    ⟨_,C.ker_powerCoverMap_le B X hr i⟩ x

@[simp] theorem adelicBlockInclusion_right (i : Fin B.length) (x : (X i).adelicPower) (v : V) :
    (C.adelicBlockInclusion B X hr i x).right v = ambientBlock B i (x.val.right v) := by
  obtain ⟨y,rfl⟩ := (X i).powerCoverMap_surjective x
  rw [adelicBlockInclusion_powerCoverMap]
  exact C.placeBlockInclusion_right v B X hr i (y.val v)

theorem adelicBlockInclusion_commute {i j : Fin B.length} (hij : i ≠ j)
    (x : (X i).adelicPower) (y : (X j).adelicPower) :
    Commute (C.adelicBlockInclusion B X hr i x) (C.adelicBlockInclusion B X hr j y) := by
  obtain ⟨a,rfl⟩ := (X i).powerCoverMap_surjective x
  obtain ⟨b,rfl⟩ := (X j).powerCoverMap_surjective y
  rw [adelicBlockInclusion_powerCoverMap,adelicBlockInclusion_powerCoverMap]
  exact (C.restrictedBlockInclusion_commute B X hr hij a b).map C.datum.coverMap

section Local
variable [DecidableEq (NumberFieldPlace K)]

theorem localEmbedding_mem_adelicPower (v : V) (x : (S C v).Extension)
    (hx : x.right ∈ determinantPowerSubgroup n r (placeCompletion K v)) :
    C.datum.localEmbedding v x ∈ C.adelicPower := by
  intro w
  rw [C.datum.localEmbedding_right]
  by_cases h : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same]
    exact hx
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
    exact one_mem _

def powerSingle (v : V) (x : (S C v).Extension)
    (hx : x.right ∈ determinantPowerSubgroup n r (placeCompletion K v)) : C.powerFamilies :=
  ⟨RestrictedProduct.mulSingle C.datum.liftedLevel v x, by
    intro w
    by_cases h : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same]
      exact hx
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
      exact one_mem _⟩

theorem restrictedBlockInclusion_powerSingle (i : Fin B.length) (v : V)
    (x : (S (X i) v).Extension)
    (hx : x.right ∈ determinantPowerSubgroup n (B.size i) (placeCompletion K v)) :
    C.restrictedBlockInclusion B X hr i ((X i).powerSingle v x hx) =
      RestrictedProduct.mulSingle C.datum.liftedLevel v (C.placeBlockInclusion v B X hr i x) := by
  apply RestrictedProduct.ext
  intro w
  change C.placeBlockInclusion w B X hr i (RestrictedProduct.mulSingle (X i).datum.liftedLevel v x w) =
    RestrictedProduct.mulSingle C.datum.liftedLevel v (C.placeBlockInclusion v B X hr i x) w
  by_cases h : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same,RestrictedProduct.mulSingle_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,RestrictedProduct.mulSingle_eq_of_ne _ _ h,map_one]

theorem adelicBlockInclusion_localEmbedding (i : Fin B.length) (v : V)
    (x : (S (X i) v).Extension)
    (hx : x.right ∈ determinantPowerSubgroup n (B.size i) (placeCompletion K v)) :
    C.adelicBlockInclusion B X hr i
      ⟨(X i).datum.localEmbedding v x, (X i).localEmbedding_mem_adelicPower v x hx⟩ =
      C.datum.localEmbedding v (C.placeBlockInclusion v B X hr i x) := by
  exact (C.adelicBlockInclusion_powerCoverMap B X hr i ((X i).powerSingle v x hx)).trans
    (congrArg C.datum.coverMap (C.restrictedBlockInclusion_powerSingle B X hr i v x hx))

end Local

theorem inl_mem_adelicPower (a : rootsOfUnity n K) : inl (E C) a ∈ C.adelicPower :=
  fun _ => one_mem _

@[simp] theorem adelicBlockInclusion_inl (i : Fin B.length) (a : rootsOfUnity n K) :
    C.adelicBlockInclusion B X hr i ⟨inl (E (X i)) a,(X i).inl_mem_adelicPower a⟩ =
      inl (E C) a := by
  classical
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have h := C.adelicBlockInclusion_localEmbedding B X hr i v (inl (S (X i) v) a) (one_mem _)
  rw [placeBlockInclusion_inl,C.datum.localEmbedding_inl] at h
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) h
  exact ((X i).datum.localEmbedding_inl v a).symm

theorem adelicBlockInclusion_injective (i : Fin B.length) :
    Function.Injective (C.adelicBlockInclusion B X hr i) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have he : x.val.right = 1 := by
    apply RestrictedProduct.ext
    intro v
    have h : ambientBlock B i (x.val.right v) = 1 := by
      rw [← C.adelicBlockInclusion_right B X hr i x v,hx]
      rfl
    have h' := B.leviEmbedding_injective (placeCompletion K v)
      (show B.leviEmbedding _ (Pi.mulSingle i (x.val.right v)) = B.leviEmbedding _ 1 from
        h.trans (map_one _).symm)
    have hi := congrFun h' i
    rw [Pi.mulSingle_eq_same] at hi
    exact hi
  have hxl : x = ⟨inl (E (X i)) x.val.left,(X i).inl_mem_adelicPower _⟩ :=
    Subtype.ext (NormalizedTwoCocycle.Extension.ext rfl he)
  have ha := (C.adelicBlockInclusion_inl B X hr i x.val.left).symm.trans
    ((congrArg _ hxl.symm).trans hx)
  have heq := congrArg NormalizedTwoCocycle.Extension.left ha
  exact Subtype.ext (NormalizedTwoCocycle.Extension.ext heq he)

end Langlands.KazhdanPatterson.KPTraceCoverData
