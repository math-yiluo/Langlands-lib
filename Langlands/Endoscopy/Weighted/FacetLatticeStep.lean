import Langlands.Endoscopy.Weighted.FacetIndexBounds
import Langlands.Endoscopy.Weighted.FacetQuotients

/-! # The depth-zero lattice index across one grid step -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {p v q : ToralPoint D ℚ} {e : ℕ}

namespace Iwahori

theorem mem_toward_of_openSegment (h : v ∈ openSegment ℚ p q) (a : R) :
    a ∈ toward v p R ↔ q (D.datum.root a) < v (D.datum.root a) := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := h
  let χ := D.datum.root a
  let z := s • p + u • q
  change z χ < p χ ↔ q χ < z χ
  have he : s * (p χ - z χ) = u * (z χ - q χ) := by
    dsimp only [z, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination -(s * p χ + u * q χ) * hsu
  calc
    _ ↔ 0 < p χ - z χ := sub_pos.symm
    _ ↔ 0 < s * (p χ - z χ) := (mul_pos_iff_of_pos_left hs).symm
    _ ↔ _ := by rw [he, mul_pos_iff_of_pos_left hu, sub_pos]

open Classical in
private def restrictRoots (s : Set R) : Residues R k →+ Residues R k where
  toFun z := (0, fun a => if a ∈ s then z.2 a else 0)
  map_zero' := by simp; rfl
  map_add' z w := by
    refine Prod.ext (by simp) (funext fun a => ?_)
    by_cases ha : a ∈ s <;> simp [ha]

private theorem restrictRoots_mem {s : Set R}
    (hs : ∀ τ a, t.index τ a ∈ s ↔ a ∈ s) {z : Residues R k} (hz : z ∈ t.grade v 0) :
    restrictRoots s z ∈ part t v s := by
  classical
  obtain ⟨-, h₁, -, h₃⟩ := hz
  refine ⟨⟨fun _ => rfl, fun a ha => ?_, fun τ χ => ?_, fun τ a => ?_⟩, rfl, fun a ha => ?_⟩
  · simp [restrictRoots, h₁ a ha]
  · simp [restrictRoots]
  · by_cases ha : a ∈ s <;> simp [restrictRoots, hs τ a, ha, h₃ τ a]
  · by_contra h
    exact ha (by simp [restrictRoots, h])

private theorem restrictRoots_eq {s : Set R} {z : Residues R k} (hz : z ∈ part t v s) :
    restrictRoots s z = z := by
  classical
  refine Prod.ext hz.2.1.symm (funext fun a => ?_)
  by_cases ha : a ∈ s
  · simp [restrictRoots, ha]
  · have he : z.2 a = 0 := by_contra fun hn => ha (hz.2.2 a hn)
    simp [restrictRoots, ha, he]

private theorem restrictRoots_zero_iff {s : Set R} (z : Residues R k) :
    restrictRoots s z = 0 ↔ ∀ a ∈ s, z.2 a = 0 := by
  classical
  simp [restrictRoots, Prod.ext_iff, funext_iff]

end Iwahori

namespace Chart.Coordinates

open Iwahori

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {f : C.Coordinates}

theorem root_bound_step (hg : f.Gridded e) (hstep : NoCrossing R e v q)
    (X : f.lattice v 0) (a : R) :
    (rootDepth q 0 a : WithTop ℚ) ≤ P.graded.val ((f.coords X.val).2 a) ↔
      (q (D.datum.root a) < v (D.datum.root a) → (f.leading v 0 X).2 a = 0) := by
  change _ ↔ (_ → P.graded.reduce (rootDepth v 0 a) ⟨_, X.property.2 a⟩ = 0)
  rw [P.graded.ker_reduce]
  constructor
  · intro h ha
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (sub_lt_sub_left ha 0)) h
  · intro h
    rcases lt_or_ge (q (D.datum.root a)) (v (D.datum.root a)) with ha | ha
    · have hv := h ha
      by_cases ht : P.graded.val ((f.coords X.val).2 a) = ⊤
      · simp [ht]
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [← hs, WithTop.coe_lt_coe] at hv
      rw [← hs, WithTop.coe_le_coe]
      have hz : OnGrid e 0 := ⟨0, by simp⟩
      unfold rootDepth at hv ⊢
      have hh := hstep none (some a) 0 s hz (hg.2 X.val a s hs.symm)
        (by simp only [coordShift]; linarith)
      simp only [coordShift] at hh
      linarith
    · exact (WithTop.coe_le_coe.mpr (sub_le_sub_left ha 0)).trans
        (((f.mem_lattice v 0 X.val).mp X.property).2 a)

set_option synthInstance.maxHeartbeats 120000 in
/-- The index of the lattice intersection in the starting lattice of a
grid step is the size of the grade part in the incoming direction. -/
theorem lattice_relIndex_of_noCrossing : LatticeStepStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t p v q e f hc hg hv hq h hstep
  let s := toward v p R
  have hs : ∀ τ a, t.index τ a ∈ s ↔ a ∈ s := by
    intro τ a
    dsimp only [s]
    rw [mem_toward_of_openSegment h, mem_toward_of_openSegment h]
    constructor <;> intro ha <;> linarith [hv τ a, hq τ a]
  let φ := (restrictRoots (k := k) s).comp (f.leading v 0)
  have hker : (f.lattice q 0).addSubgroupOf (f.lattice v 0) = φ.ker := by
    ext X
    change X.val ∈ f.lattice q 0 ↔ restrictRoots s (f.leading v 0 X) = 0
    rw [f.mem_lattice, and_iff_right ((f.mem_lattice v 0 X.val).mp X.property).1,
      restrictRoots_zero_iff]
    refine forall_congr' fun a => ?_
    dsimp only [s]
    rw [root_bound_step hg hstep X a, mem_toward_of_openSegment h]
  have hrange : (φ.range : Set (Residues R k)) = part t v s := by
    ext z
    constructor
    · rintro ⟨X, rfl⟩
      exact restrictRoots_mem hs ((hc.leading_range 0 hv f).le ⟨X, rfl⟩)
    · intro hz
      obtain ⟨X, hX⟩ := (hc.leading_range 0 hv f).ge hz.1
      exact ⟨X, (congrArg (restrictRoots s) hX).trans (restrictRoots_eq hz)⟩
  rw [AddSubgroup.relIndex, hker, AddSubgroup.index_ker]
  exact congrArg (fun S : Set (Residues R k) => Nat.card S) hrange

end Chart.Coordinates
end Langlands.Endoscopy.Weighted.Facet
