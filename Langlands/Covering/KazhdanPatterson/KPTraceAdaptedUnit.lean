import Langlands.Covering.KazhdanPatterson.KPTraceSmoothTensor
import Langlands.TraceFormula.RestrictedTensor.LocalOperator

/-! # Level units adapted to a local test -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.Topology Filter Set Hecke
open scoped Classical

variable {Y A : Type*} [Group Y] [CommGroup A] {j : A →* Y} {χ : A →* ℂˣ}
  {f b : Y → ℂ} {L : Subgroup Y}

theorem kpTraceLevelUnit.left (hf : kpTraceLevelUnit L j χ f)
    (hj : ∀ a, j a ∈ Subgroup.center Y) (k : Y) (hk : k ∈ L) (g : Y) : f (k*g) = f g := by
  have h (x : Y) (hx : f x ≠ 0) (y : Y) (hy : y ∈ L) : f (y*x) = f x := by
    obtain ⟨a,l,hl,rfl⟩ := hf.2.2 x hx
    rw [← mul_assoc,Subgroup.mem_center_iff.mp (hj a),mul_assoc,hf.1,hf.1,
      hf.2.1 _ (L.mul_mem hy hl),hf.2.1 _ hl]
  by_cases hg : f g = 0
  · by_cases h' : f (k*g) = 0
    · exact h'.trans hg.symm
    simpa using (h _ h' _ (L.inv_mem hk)).symm
  exact h _ hg k hk

theorem exists_kpTraceLevelUnit (L : Subgroup Y) (χ : A →* ℂˣ)
    (hj : ∀ a, j a ∈ L → a = 1) : ∃ f : Y → ℂ, kpTraceLevelUnit L j χ f := by
  let P (y : Y) (a : A) := (j a)⁻¹ * y ∈ L
  let f (y : Y) : ℂ := if h : ∃ a, P y a then (χ h.choose : ℂ) else 0
  have he (a : A) (k : Y) (hk : k ∈ L) : f (j a * k) = (χ a : ℂ) := by
    have h : ∃ c, P (j a * k) c := ⟨a,by simpa [P] using hk⟩
    rw [show f (j a * k) = (χ h.choose : ℂ) from dite_eq_left h]
    have hm : (j h.choose)⁻¹ * (j a * k) ∈ L := h.choose_spec
    have hca : h.choose⁻¹ * a = 1 := hj _ (by
      rw [map_mul,map_inv]
      simpa [mul_assoc] using L.mul_mem hm (L.inv_mem hk))
    rw [inv_mul_eq_one.mp hca]
  have hsub (y : Y) (hy : f y ≠ 0) : ∃ a, ∃ k ∈ L, y = j a * k := by
    have h : ∃ a, P y a := by_contra fun hn => hy (dite_eq_right hn)
    exact ⟨h.choose,_,h.choose_spec,(mul_inv_cancel_left _ _).symm⟩
  refine ⟨f,?_,fun k hk => by simpa using he 1 k hk,hsub⟩
  intro a y
  by_cases hy : f y = 0
  · rw [hy,mul_zero]
    by_contra hn
    obtain ⟨c,k,hk,h⟩ := hsub _ hn
    have h' : y = j (a⁻¹ * c) * k := by rw [map_mul,map_inv,mul_assoc,← h,inv_mul_cancel_left]
    rw [h',he _ _ hk] at hy
    exact (χ _).ne_zero hy
  obtain ⟨c,k,hk,rfl⟩ := hsub y hy
  rw [← mul_assoc,← map_mul,he _ _ hk,he _ _ hk,map_mul,Units.val_mul]

variable [TopologicalSpace Y] [IsTopologicalGroup Y]

theorem kpTraceLevelUnit.locallyConstant (hf : kpTraceLevelUnit L j χ f) (ho : IsOpen (L : Set Y)) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun y =>
    ⟨(fun z => y⁻¹ * z) ⁻¹' (L : Set Y),ho.preimage (continuous_const.mul continuous_id),
      by simp,fun z hz => ?_⟩
  simpa using hf.right y (y⁻¹*z) hz

theorem kpTraceLevelUnit.compact [T2Space Y] [Finite A] (hf : kpTraceLevelUnit L j χ f)
    (hc : IsCompact (L : Set Y)) : HasCompactSupport f := by
  have h : IsCompact (⋃ a, (fun k => j a * k) '' (L : Set Y)) :=
    isCompact_iUnion (fun a => hc.image (continuous_const.mul continuous_id))
  apply HasCompactSupport.of_support_subset_isCompact h
  intro y hy
  obtain ⟨a,k,hk,rfl⟩ := hf.2.2 y hy
  exact mem_iUnion.mpr ⟨a,k,hk,rfl⟩

/-- A level unit whose subgroup fixes the given test `b` on the left. -/
def kpTraceAdaptedUnit (j : A →* Y) (χ : A →* ℂˣ) (b f : Y → ℂ) : Prop :=
  ∃ L : Subgroup Y, IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
    kpTraceLevelUnit L j χ f ∧ ∀ k ∈ L, ∀ g, b (k*g) = b g

variable [T2Space Y] [Finite A]

theorem exists_kpTraceAdaptedUnit [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (hj : Function.Injective j) (χ : A →* ℂˣ) (hl : IsLocallyConstant b) (hc : HasCompactSupport b) :
    ∃ f, kpTraceAdaptedUnit j χ b f := by
  obtain ⟨N,ho,h1,hinv⟩ := kpTrace_local_right_level (hl.comp_continuous continuous_inv)
    (hc.comp_homeomorph (Homeomorph.inv Y))
  let S := j '' ({1} : Set A)ᶜ
  have hs : S.Finite := (Set.toFinite _).image j
  have h1s : (1 : Y) ∈ Sᶜ := by
    rintro ⟨a,ha,h⟩
    exact ha (hj (h.trans (map_one j).symm))
  obtain ⟨U,hu,hsub⟩ := TraceFormula.RestrictedTensor.exists_compact_openSubgroup_subset
    (inter_mem (ho.mem_nhds h1) (hs.isClosed.isOpen_compl.mem_nhds h1s))
  obtain ⟨f,hf⟩ := exists_kpTraceLevelUnit U.toSubgroup χ (j := j) fun a ha => by
    by_contra hn
    exact (hsub ha).2 ⟨a,hn,rfl⟩
  refine ⟨f,U.toSubgroup,U.isOpen,hu,hf,fun k hk g => ?_⟩
  simpa using hinv g⁻¹ k⁻¹ (hsub (U.inv_mem hk)).1

theorem kpTraceAdaptedUnit.properties [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [μ.IsHaarMeasure] (hf : kpTraceAdaptedUnit j χ b f)
    (hb : ∀ a y, b (j a * y) = (χ a : ℂ) * b y) :
    IsLocallyConstant f ∧ HasCompactSupport f ∧ (∀ a y, f (j a * y) = (χ a : ℂ) * f y) ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, convolutionIntegral μ f b y = c * b y := by
  obtain ⟨L,ho,hc,hf,hi⟩ := hf
  exact ⟨hf.locallyConstant ho,hf.compact hc,hf.1,
    hf.convolution μ (hf.locallyConstant ho).continuous (hf.compact hc) hb hi⟩

end Langlands.KazhdanPatterson
