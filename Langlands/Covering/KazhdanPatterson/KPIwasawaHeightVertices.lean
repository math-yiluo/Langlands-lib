import Langlands.Covering.KazhdanPatterson.KPLatticeParabolic
import Mathlib.Data.Fin.Tuple.Sort

/-! # Iwasawa interpretation of all height vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape reindex)
open GeneralLinearGroup (integralSubgroup mem_integralSubgroup)
open Chambers Finset BaseChange.TwistedVanDijk
open scoped Classical

variable {r : ℕ} (B : BlockShape (r+1))
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "I" => Fin B.length
local notation "J" => Fin (r+1)
local notation "G" => GeneralLinear (r+1) F
local notation "K" => integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)

/-- Logarithms of the absolute diagonal block determinants. -/
def iwasawaVector (p : G) (i : I) : ℝ :=
  Real.log (LocalField.residueNormalizedAbsoluteValue F (diagonalAt B p i).det)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem exists_chamber (e : Equiv.Perm I) (g : G) :
    ∃ p : G, InChamber B e p ∧ ∃ k ∈ K, g = p * k := by
  let f := e ∘ B.coordinateBlock
  let σ := Tuple.sort f
  let R := reindex (R := F) σ
  obtain ⟨u,hu,ht⟩ := GeneralLinear.Iwasawa.exists_mul_upperTriangular
    (ValuativeRel.valuation F) (r+1) (R.symm g)
  have hu' : u ∈ K := mem_integralGL_of_mem_integralRange hu
  have hk : R u ∈ K := by
    rw [mem_integralSubgroup] at hu' ⊢
    rw [← map_inv]
    exact ⟨fun i j => hu'.1 (σ.symm i) (σ.symm j), fun i j => hu'.2 (σ.symm i) (σ.symm j)⟩
  refine ⟨R (R.symm g * u), ?_, (R u)⁻¹, (K).inv_mem hk, by simp⟩
  intro i j a b hij
  have hlt : σ.symm (B.index j b) < σ.symm (B.index i a) := by
    by_contra! h
    have hm : Monotone (f ∘ σ) := Tuple.monotone_sort f
    have he := hm h
    simp only [Function.comp_apply, Equiv.apply_symm_apply, f, BlockShape.coordinateBlock] at he
    change e (B.indexEquiv.symm (B.indexEquiv ⟨i,a⟩)).1 ≤
      e (B.indexEquiv.symm (B.indexEquiv ⟨j,b⟩)).1 at he
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at he
    exact hij.not_ge he
  exact ht hlt

section Order
variable {m : ℕ} {h : Finset (Fin m) → ℝ} {v : Fin m → ℝ}

/-- Assign distinct increasing ranks to the successive choices of first index. -/
private theorem rank_of_vertex {s : Finset (Fin m)} (hv : IsVertex h s v) :
    ∃ f : Fin m → ℕ, Set.InjOn f (s : Set (Fin m)) ∧
      ∀ i ∈ s, v i = h (s.filter fun j => f i ≤ f j) - h (s.filter fun j => f i < f j) := by
  rw [IsVertex] at hv
  obtain rfl | ⟨i,hi,he,hv⟩ := hv
  · exact ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨f,hf,hv'⟩ := rank_of_vertex hv
  let g (j : Fin m) : ℕ := if j = i then 0 else f j + 1
  refine ⟨g,?_,?_⟩
  · intro a ha b hb hab
    by_cases h1 : a = i <;> by_cases h2 : b = i
    · exact h1.trans h2.symm
    · simp [g,h1,h2] at hab
    · simp [g,h1,h2] at hab
    · exact hf (mem_erase.mpr ⟨h1,ha⟩) (mem_erase.mpr ⟨h2,hb⟩) (by simpa [g,h1,h2] using hab)
  intro j hj
  by_cases hji : j = i
  · subst j
    rw [show s.filter (fun k => g i ≤ g k) = s by ext; simp [g],
      show s.filter (fun k => g i < g k) = s.erase i by
        ext k; by_cases hki : k = i <;> simp [g,hki,and_comm], he]
  · rw [hv' j (mem_erase.mpr ⟨hji,hj⟩)]
    congr 2 <;> ext k <;> by_cases hki : k = i <;> simp [g,hki,hji]
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

private theorem order_of_vertex (hv : IsVertex h univ v) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, v i = h (univ.filter fun j => e i ≤ e j) -
      h (univ.filter fun j => e i < e j) := by
  obtain ⟨f,hf,hv'⟩ := rank_of_vertex hv
  have hi : Function.Injective f := fun _ _ => hf (mem_univ _) (mem_univ _)
  let σ := Tuple.sort f
  have hm : StrictMono (f ∘ σ) := (Tuple.monotone_sort f).strictMono_of_injective
    (hi.comp σ.injective)
  refine ⟨σ.symm,fun i => ?_⟩
  have hle (j) : σ.symm i ≤ σ.symm j ↔ f i ≤ f j := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      (hm.le_iff_le (a := σ.symm i) (b := σ.symm j)).symm
  have hlt (j) : σ.symm i < σ.symm j ↔ f i < f j := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      (hm.lt_iff_lt (a := σ.symm i) (b := σ.symm j)).symm
  simpa only [hle,hlt] using hv' i (mem_univ i)

end Order

variable {B} {p : GeneralLinear (r+1) F} {e : Equiv.Perm (Fin B.length)}

theorem InChamber.coordinate (hp : InChamber B e p) (i : I) :
    iwasawaVector B p i = latticeHeight B p (univ.filter fun j => e i ≤ e j) -
      latticeHeight B p (univ.filter fun j => e i < e j) := by
  let s := univ.filter fun j => e i ≤ e j
  have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have he : univ.filter (fun j => e i < e j) = s.erase i := by
    ext j
    simp [s, lt_iff_le_and_ne, ne_comm,and_comm]
  rw [hp.latticeHeight_eq (fun _ hj _ hjk => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hj).2.trans hjk⟩),
    hp.latticeHeight_eq (fun _ hj _ hjk => mem_filter.mpr
      ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hj).2 hjk⟩), he, sum_erase_eq_sub hi]
  exact (sub_sub_cancel _ _).symm

private theorem InChamber.vertex (hp : InChamber B e p) (s : Finset I)
    (hs : ∀ i ∈ s, ∀ j, e i ≤ e j → j ∈ s) : IsVertex (latticeHeight B p) s (iwasawaVector B p) := by
  rw [IsVertex]
  by_cases h : s = ∅
  · exact Or.inl h
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image e (nonempty_iff_ne_empty.mpr h)
  have ht : ∀ j ∈ s.erase i, ∀ k, e j ≤ e k → k ∈ s.erase i := by
    intro j hj k hjk
    obtain ⟨hji,hjs⟩ := mem_erase.mp hj
    refine mem_erase.mpr ⟨?_,hs j hjs k hjk⟩
    rintro rfl
    exact hji (e.injective (le_antisymm hjk (hmin j hjs)))
  refine Or.inr ⟨i,hi,?_,hp.vertex (s.erase i) ht⟩
  rw [hp.latticeHeight_eq hs, hp.latticeHeight_eq ht, sum_erase_eq_sub hi]
  exact (sub_sub_cancel _ _).symm
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

variable (B)
/-- The height vectors used for `latticeWeight` are exactly the Iwasawa
vectors for the parabolics with this common Levi. -/
theorem isVertex_iff_iwasawa (g : G) (v : I → ℝ) :
    IsVertex (latticeHeight B g) univ v ↔
      ∃ (e : Equiv.Perm I) (p : G), InChamber B e p ∧ (∃ k ∈ K, g = p * k) ∧
        v = iwasawaVector B p := by
  constructor
  · intro hv
    obtain ⟨e,he⟩ := order_of_vertex hv
    obtain ⟨p,hp,k,hk,rfl⟩ := exists_chamber B e g
    rw [latticeHeight_right B p k hk] at he
    exact ⟨e,p,hp,⟨k,hk,rfl⟩,funext fun i => (he i).trans (hp.coordinate i).symm⟩
  · rintro ⟨e,p,hp,⟨k,hk,rfl⟩,rfl⟩
    rw [latticeHeight_right B p k hk]
    exact hp.vertex univ fun _ _ _ _ => mem_univ _

end Langlands.KazhdanPatterson.KPLeviClass
