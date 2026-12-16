import Langlands.Covering.KazhdanPatterson.KPJointScalarTest
import Langlands.Covering.KazhdanPatterson.KPJointInsertTest
import Langlands.Covering.KazhdanPatterson.KPTraceWordFactors

/-! # Ordered insertions in the finite factors of joint tests -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global Filter KTheory HarmonicAnalysis
open NormalizedTwoCocycle.Extension (inl)
open GlobalClassFieldTheory.Reciprocity Automorphic CompletionPadic Langlands.Unramified Correspondence
open KPSphericalCuspidalFamily
open private coord_cont from Langlands.Covering.KazhdanPatterson.KPTraceWordFactors
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
  {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "A" => Fin 3 × Bool
local notation "L" => fun v : FinitePlace K => GeneralLinear 2 (placeCompletion K (.inl v))
local notation "B" => fun v : FinitePlace K => (C.datum.localCocycle (.inl v)).Extension
local notation "X" => fun w : W => FiniteLocalGL K 2 w.val
local notation "μ" => fun w : W => sphericalHaar (padicField w.val) 1
local notation "j" => fun w : W => kpTraceLinearCoordinate (r := 1) w.val
local notation "b" => fun (w : W) (y : A) => ⇑(kpTraceLinearLetter (r := 1) (w,y))
local notation "i" => fun w : W => w.val

private local instance (v : FinitePlace K) : (sphericalHaar (padicField v) 1).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) 1

/-- Insert the ordinary word at the finite coordinates alone. -/
def kpJointWordLinear (l : List (W × A)) (f : ∀ v, (L) v → ℂ) : ∀ v, (L) v → ℂ :=
  kpTraceInsertWordAt («X» := fun t : W × A => (X) t.1) (G := L)
    (fun t => (μ) t.1) (fun t => t.1.val) (fun t => (j) t.1) (fun t => (b) t.1 t.2) l f

variable {G : {v // v ∉ V} → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
  [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure]
  (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
  (F : ∀ w, Fin 3 → Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w))
  (a : ∀ w : {v // v ∉ V}, G w → (C.datum.localCocycle (.inl w.val)).Extension)
local notation "d" => fun (w : W) (y : A) => ⇑(kpTraceWordTest (m := 1) ν U hU F (w,y))

/-- Insert the covering word using the given maps to the finite factors of the adelic cover. -/
def kpJointWordCover (l : List (W × A)) (u : ∀ v, (B) v → ℂ) : ∀ v, (B) v → ℂ :=
  kpTraceInsertWordAt («X» := fun t : W × A => G t.1) («G» := B)
    (fun t => ν t.1) (fun t => t.1.val) (fun t => a t.1) (fun t => (d) t.1 t.2) l u

variable (l : List ({v // v ∉ V} × Fin 3 × Bool))
  (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
  (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)

theorem kpJointWordLinear.place (w : W) :
    kpJointWordLinear l f w.val = kpTraceInsertWord («X» := fun _ : A => (X) w)
      (fun _ => (μ) w) (fun _ => (j) w) ((b) w) (kpTracePlaceWord w l) (f w.val) :=
  kpTraceInsertWordAt.place («X» := X) (G := L) μ i Subtype.val_injective j b l f w

theorem kpJointWordCover.place (w : W) :
    kpJointWordCover C ν U hU F a l u w.val = kpTraceInsertWord («X» := fun _ : A => G w)
      (fun _ => ν w) (fun _ => a w) ((d) w) (kpTracePlaceWord w l) (u w.val) :=
  kpTraceInsertWordAt.place («X» := G) («G» := B) ν i Subtype.val_injective a d l u w

theorem kpJointWord_away (v : FinitePlace K) (hv : ∀ t ∈ l, v ≠ t.1.val) :
    kpJointWordLinear l f v = f v ∧ kpJointWordCover C ν U hU F a l u v = u v := by
  unfold kpJointWordLinear kpJointWordCover
  exact ⟨kpTraceInsertWordAt.away _ _ _ _ l f v hv, kpTraceInsertWordAt.away _ _ _ _ l u v hv⟩

variable {C f u}

theorem kpJointFiniteData.word (h : kpJointFiniteData C f u)
    (hm : ∀ w : W, C.WordMatch ν U hU F a w (f w.val) (u w.val)) :
    kpJointFiniteData C (kpJointWordLinear l f) (kpJointWordCover C ν U hU F a l u) := by
  have he (v : FinitePlace K) (hv : v ∈ V) := kpJointWord_away C ν U hU F a l f u v
    (fun t _ e => t.1.property (e ▸ hv))
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ V
    · rw [(he v hv).1, (he v hv).2]
      exact h.1 v
    · let w : W := ⟨v,hv⟩
      rw [kpJointWordLinear.place l f w, kpJointWordCover.place C ν U hU F a l u w]
      exact hm w _
  · intro v z
    by_cases hv : v ∈ V
    · rw [(he v hv).2]
      exact h.2.1 v z
    · let w : W := ⟨v,hv⟩
      rw [kpJointWordCover.place C ν U hU F a l u w]
      exact kpTraceInsertWord.covariant _ _ _ _ _
        ((C.datum.localCocycle (.inl v)).inl_mem_center z) _ (h.2.1 v z)
  · let R := (l.map fun t => t.1.val).toFinset
    filter_upwards [h.2.2, R.finite_toSet.eventually_cofinite_notMem] with v hv hr
    have e := kpJointWord_away C ν U hU F a l f u v (fun t ht e =>
      hr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, e.symm⟩)))
    rw [e.1, e.2]
    exact hv

theorem kpJointFiniteSchwartz.word (h : kpJointFiniteSchwartz C f u)
    (ha : letI := C.topology; ∀ w, Continuous (a w)) :
    kpJointFiniteSchwartz C (kpJointWordLinear l f) (kpJointWordCover C ν U hU F a l u) := by
  let := C.topology
  let := C.group
  intro v
  by_cases hv : v ∈ V
  · have he := kpJointWord_away C ν U hU F a l f u v (fun t _ e => t.1.property (e ▸ hv))
    rw [he.1, he.2]
    exact h v
  let w : W := ⟨v,hv⟩
  obtain ⟨ht,hlc,hsc⟩ := kpTrace_place_topology K 2 (.inl v)
  obtain ⟨ht',_,_⟩ := kpTrace_local_cover_topology (C.datum.localCocycle (.inl v)) (C.proj _)
  rw [kpJointWordLinear.place l f w, kpJointWordCover.place C ν U hU F a l u w]
  obtain ⟨⟨hf,hf'⟩,hu,hu'⟩ := h v
  have hb : ∀ y, Continuous ((b) w y) := fun y => (kpTraceLinearLetter (r := 1) (w,y)).continuous
  have hB : ∀ y, HasCompactSupport ((b) w y) := fun y => (kpTraceLinearLetter (r := 1) (w,y)).hasCompactSupport
  have hd : ∀ y, Continuous ((d) w y) := fun y => (kpTraceWordTest (m := 1) ν U hU F (w,y)).continuous
  have hD : ∀ y, HasCompactSupport ((d) w y) := fun y => (kpTraceWordTest (m := 1) ν U hU F (w,y)).hasCompactSupport
  exact ⟨kpTraceInsertWord.schwartz («X» := fun _ : A => (X) w) (fun _ => (μ) w)
    _ (fun _ => coord_cont (r := 1) w.val) hb hB hf hf',
    kpTraceInsertWord.schwartz («X» := fun _ : A => G w) (fun _ => ν w) _ (fun _ => ha w) hd hD hu hu'⟩

end Langlands.KazhdanPatterson
