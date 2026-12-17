import Langlands.Covering.KazhdanPatterson.KPLeviLiftCorrection
import Langlands.Covering.KazhdanPatterson.KPLeviContinuousBlock

/-! # Place block homomorphisms preserving the tame splittings -/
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
open GeneralLinearGroup (integralSubgroup)
open ValuativeRel
local notation "T" => kpNumberFieldTamePlaces (K := K) n
local notation "L" m:arg w:arg => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) T m w
open Langlands.Covering.GenuineAutomorphic
local notation "V" => NumberFieldPlace K
local notation "S" X:arg w:arg => (KPTraceCoverData.datum X).localCocycle w

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

private theorem exists_tamePlaceBlock (v : V) (i : Fin B.length) :
    ∃ f : (S (X i) v).Extension →* (S C v).Extension,
      (∀ x, (f x).right = ambientBlock B i x.right) ∧
      (∀ x, x.right ∈ determinantPowerSubgroup n (B.size i) (placeCompletion K v) →
        f x = C.placeBlockInclusion v B X hr i x) ∧
      (v ∈ T → ∀ x, x ∈ (X i).datum.liftedLevel v → f x ∈ C.datum.liftedLevel v) := by
  by_cases hv : v ∈ T
  case neg => exact ⟨_,C.placeBlockInclusion_right v B X hr i,fun _ _ => rfl,fun h => (hv h).elim⟩
  cases v with
  | inr w => exact False.elim hv
  | inl p =>
    let v : V := Sum.inl p
    let a : L (B.size i) v →* L r v :=
      ((ambientBlock B i).comp (L (B.size i) v).subtype).codRestrict _ fun z =>
        (tameLevel_eq_integral p hv _).ge (ambientBlock_mem_integral B _ i
          ((tameLevel_eq_integral p hv _).le z.property))
    let f := C.placeBlockInclusion v B X hr i
    let d := determinant.comp (projection (S (X i) v))
    let J := (powMonoidHom (α := (placeCompletion K v)ˣ) n).range
    let j := (X i).datum.levelLift v
    let g := (C.datum.levelLift v).comp a
    have h (x) : (f (j x)).right = (g x).right := C.placeBlockInclusion_right v B X hr i _
    have he (x) (hx : d (j x) ∈ J) : f (j x) = g x := by
      have hy := C.placeBlockInclusion_tame p B X hr hv i (j x) ⟨x,rfl⟩ hx
      exact NormalizedTwoCocycle.Extension.ext ((C.datum.mem_liftedLevel_iff v _).mp hy).1 (h x)
    obtain ⟨δ,hδ,hd⟩ := exists_correctedLift (S C v) f d hζ C.ε J
      (fun x => ⟨x,rfl⟩) j g h he
    refine ⟨correctedLift (S C v) f d δ, fun x => (correctedLift_right _ _ _ _ x).trans
      (C.placeBlockInclusion_right v B X hr i _), fun _ hx => correctedLift_eq _ _ _ _ (hδ hx), ?_⟩
    rintro _ _ ⟨x,rfl⟩
    exact (hd x).symm ▸ (show g x ∈ C.datum.liftedLevel v from ⟨a x,rfl⟩)

/-- A block lift on the entire place cover, agreeing with the Bruhat-coordinate
inclusion over determinant powers and respecting the specified level at tame places. -/
def tamePlaceBlock (v : V) (i : Fin B.length) : (S (X i) v).Extension →* (S C v).Extension :=
  (C.exists_tamePlaceBlock B X hr v i).choose

@[simp] theorem tamePlaceBlock_right (v : V) (i : Fin B.length) (x : (S (X i) v).Extension) :
    (C.tamePlaceBlock B X hr v i x).right = ambientBlock B i x.right :=
  (C.exists_tamePlaceBlock B X hr v i).choose_spec.1 x

theorem tamePlaceBlock_eq (v : V) (i : Fin B.length) (x : (S (X i) v).Extension)
    (hx : x.right ∈ determinantPowerSubgroup n (B.size i) (placeCompletion K v)) :
    C.tamePlaceBlock B X hr v i x = C.placeBlockInclusion v B X hr i x :=
  (C.exists_tamePlaceBlock B X hr v i).choose_spec.2.1 x hx

theorem tamePlaceBlock_level (v : V) (i : Fin B.length) (hv : v ∈ T)
    (x : (S (X i) v).Extension) (hx : x ∈ (X i).datum.liftedLevel v) :
    C.tamePlaceBlock B X hr v i x ∈ C.datum.liftedLevel v :=
  (C.exists_tamePlaceBlock B X hr v i).choose_spec.2.2 hv x hx

theorem continuous_tamePlaceBlock (v : V) (i : Fin B.length) :
    letI := C.topology v
    letI := (X i).topology v
    Continuous (C.tamePlaceBlock B X hr v i) := by
  let := C.topology v
  let := (X i).topology v
  let := C.group v
  let := (X i).group v
  have hb : Continuous (ambientBlock (F := placeCompletion K v) B i) :=
    (B.leviEmbeddingContinuous (placeCompletion K v)).continuous.comp
      (continuous_mulSingle (A := fun j => GeneralLinear (B.size j) (placeCompletion K v)) i)
  exact continuous_lift_of_isLocalHomeomorph (C.proj v) ((X i).powerMapOpenAtOne_place v)
    (S C v).ker_projection_le_center ((S C v).ker_projection_pow n coefficient_pow)
    ((ambientBlock B i).comp (projection (S (X i) v))) (hb.comp ((X i).proj v).continuous)
    _ (C.tamePlaceBlock_right B X hr v i)

end Langlands.KazhdanPatterson.KPTraceCoverData
