import Langlands.Endoscopy.Weighted.RelativeRootReflections
import Langlands.LinearAlgebra.RootFaceReflection

/-! # Integral cocharacters defining the real Levi faces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard GMFamily InvariantFrame Classical
open scoped TensorProduct RealInnerProductSpace

variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- A fixed integral cocharacter, written on the character lattice. -/
structure Direction (σ : Γ →* D.datum.Aut) where
  z : D.X →ₗ[ℤ] ℤ
  fixed (g : Γ) (x : D.X) : z ((σ g).weightEquiv x) = z x

namespace Direction

variable (d : Direction σ)

def zeros : Set D.I := {i | d.z (D.datum.root i) = 0}

theorem cut : InvariantCut σ d.zeros := ⟨d.z, d.fixed, fun _ => Iff.rfl⟩

/-- The fixed real vector defined by this cocharacter. -/
def point : ambient e σ :=
  let y := D.datum.flip.toPerfPair.symm d.z
  have hy (x : D.X) : D.datum.toLinearMap x y = d.z x :=
    LinearMap.congr_fun (D.datum.flip.toPerfPair.apply_symm_apply d.z) x
  ⟨vector e y, by
    refine ⟨by simp [geometricFlat, BasedDatum.roots], ?_⟩
    intro g x
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
      change a • e (vector e y) (ratMap D.X ((σ g).weightEquiv x)) =
        a • e (vector e y) (ratMap D.X x)
      rw [eval_vector, eval_vector, hy, hy, d.fixed]
    | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]⟩

theorem point_apply (x : D.X) : e (d.point e).val (ratMap D.X x) = (d.z x : ℝ) := by
  rw [point, eval_vector]
  exact congrArg Int.cast (LinearMap.congr_fun (D.datum.flip.toPerfPair.apply_symm_apply d.z) x)

theorem point_mem : d.point e ∈ inside e σ M ↔ M ⊆ d.zeros := by
  constructor
  · intro hv i hi
    have h : e (d.point e).val (ratMap D.X (D.datum.root i)) = 0 := hv.1 _ ⟨i, hi, rfl⟩
    rwa [point_apply, Int.cast_eq_zero] at h
  · intro h
    refine ⟨?_, (d.point e).property.2⟩
    rintro _ ⟨i, hi, rfl⟩
    change e (d.point e).val (ratMap D.X (D.datum.root i)) = 0
    rw [point_apply, Int.cast_eq_zero]
    exact h hi

end Direction

/-- Realize the root signs on the image lattice of a fixed functional.
This avoids making any finiteness assumption on the acting group. -/
theorem exists_direction (v : ambient e σ) :
    ∃ d : Direction σ, (∀ i, 0 < d.z (D.datum.root i) ↔ 0 < e v.val (ratMap D.X (D.datum.root i))) ∧
      ∀ i, i ∈ d.zeros ↔ e v.val (ratMap D.X (D.datum.root i)) = 0 := by
  let f := ((e v.val).restrictScalars ℤ).comp (ratMap D.X)
  let N := LinearMap.range f
  let : Module.Finite ℤ N := Module.Finite.range f
  let : Module.Free ℤ N := Module.free_of_finite_type_torsion_free'
  let := Fintype.ofFinite D.I
  let a : D.I × Bool → N := fun j =>
    if j.2 then f.rangeRestrict (D.datum.root j.1) else -f.rangeRestrict (D.datum.root j.1)
  let b := (TensorProduct.isBaseChange ℤ N ℝ).toDualBaseChange
  let φ : D.I × Bool → Module.Dual ℤ N →ₗ[ℤ] ℤ := fun j => Module.Dual.eval ℤ N (a j)
  let ψ : D.I × Bool → (ℝ ⊗[ℤ] Module.Dual ℤ N) →ₗ[ℝ] ℝ := fun j =>
    (Module.Dual.eval ℝ _ (1 ⊗ₜ[ℤ] a j)).comp b.toLinearMap
  have hψ (j : D.I × Bool) (t : ℝ) (z : Module.Dual ℤ N) :
      ψ j (t ⊗ₜ z) = t * (φ j z : ℝ) := by
    change b (t ⊗ₜ[ℤ] z) (1 ⊗ₜ[ℤ] a j) = t * (z (a j) : ℝ)
    rw [show b (t ⊗ₜ[ℤ] z) (1 ⊗ₜ[ℤ] a j) = _ from
      (TensorProduct.isBaseChange ℤ N ℝ).toDualBaseChange_tmul t z (a j)]
    simp
  let w := b.symm (N.subtype.liftBaseChange ℝ)
  obtain ⟨z, hz⟩ := Langlands.LinearAlgebra.RootFaceCone.exists_int_sign_realization
    Finset.univ φ ψ hψ w
  let d : Direction σ := ⟨z.comp f.rangeRestrict,
    fun g x => congrArg z (Subtype.ext (v.property.2 g (ratMap D.X x)))⟩
  have h (j : D.I × Bool) : 0 < z (a j) ↔ 0 < (a j).val := by
    have ht := hz j (Finset.mem_univ _)
    change 0 < z (a j) ↔ 0 < b (b.symm _) (1 ⊗ₜ[ℤ] a j) at ht
    rw [LinearEquiv.apply_symm_apply, LinearMap.liftBaseChange_one_tmul] at ht
    exact ht
  have hp (i : D.I) : 0 < d.z (D.datum.root i) ↔ 0 < e v.val (ratMap D.X (D.datum.root i)) :=
    h (i, true)
  refine ⟨d, hp, fun i => ?_⟩
  have hn := h (i, false)
  change 0 < z (-f.rangeRestrict (D.datum.root i)) ↔ 0 < (-f.rangeRestrict (D.datum.root i)).val at hn
  rw [map_neg, Submodule.coe_neg, neg_pos, neg_pos] at hn
  change d.z (D.datum.root i) < 0 ↔ e v.val (ratMap D.X (D.datum.root i)) < 0 at hn
  change d.z (D.datum.root i) = 0 ↔ _
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, hp, hn, not_lt]

variable [FiniteDimensional ℝ V]

/-- A relative root vanishes on a Levi flat precisely when its index is in the cut. -/
theorem restrictedRoot_zero (h : InvariantCut σ M) (i : D.I) :
    restrictedRoot (inside e σ M) (relativeRoot e σ i) = 0 ↔ i ∈ M := by
  rw [restrictedRoot_eq_zero_iff_forall_inner]
  constructor
  · intro hz
    obtain ⟨v, hv, hi⟩ := h.exists_vector e
    let w : ambient e σ := ⟨v, ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩⟩
    exact (hi i).mpr ((inner_relativeRoot e i w).symm.trans (hz w hv))
  · intro hi w hw
    rw [inner_relativeRoot]
    exact hw.1 _ ⟨i, hi, rfl⟩

namespace Direction

variable (d : Direction σ)

/-- Positive restricted roots of an invariant direction within `S`. -/
def positive (S : Set D.I) : Finset (ambient e σ) :=
  posSet (relativeRoots e σ S) (d.point e)

theorem mem_positive {i : D.I} (hi : i ∈ S) :
    relativeRoot e σ i ∈ d.positive e S ↔ 0 < d.z (D.datum.root i) := by
  rw [positive, mem_posSet_iff, and_iff_right ((mem_relativeRoots e).mpr ⟨i, hi, rfl⟩),
    inner_relativeRoot, point_apply, Int.cast_pos]

theorem positive_eq (S : Set D.I) :
    d.positive e S = relativeRoots e σ (S ∩ {i | 0 < d.z (D.datum.root i)}) := by
  ext r
  rw [mem_relativeRoots]
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := (mem_relativeRoots e).mp (mem_posSet_iff.mp h).1
    exact ⟨i, ⟨hi, (d.mem_positive e hi).mp h⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
    exact (d.mem_positive e hi).mpr hp

theorem positive_face (hm : M ⊆ d.zeros) (S : Set D.I) :
    d.positive e S ∈ faces (relativeRoots e σ S) (inside e σ M) :=
  mem_faces_iff.mpr ⟨_, (d.point_mem e).mpr hm, rfl⟩

theorem positive_chamber (h : InvariantCut σ M) (hz : S ∩ d.zeros = M) :
    d.positive e S ∈ parabolics (relativeRoots e σ S) (inside e σ M) := by
  refine mem_parabolics_iff.mpr ⟨d.point e, ⟨(d.point_mem e).mpr (hz ▸ Set.inter_subset_right), ?_⟩,
    rfl⟩
  intro r hr hn hv
  obtain ⟨i, hi, rfl⟩ := (mem_relativeRoots e).mp hr
  rw [inner_relativeRoot, point_apply, Int.cast_eq_zero] at hv
  exact hn ((h.restrictedRoot_zero e i).mpr (hz ▸ (show i ∈ S ∩ d.zeros from ⟨hi, hv⟩)))

theorem faceSpace_eq (h : InvariantCut σ M) (hm : M ⊆ d.zeros) (hs : M ⊆ S)
    (hr : IsRootSet (relativeRoots e σ S)) :
    faceSpace (relativeRoots e σ S) (inside e σ M) (d.positive e S) = inside e σ (S ∩ d.zeros) := by
  have h₀ := faceSpace_posSet_eq_leviSpaceOf hr (h.isLeviSpace_inside e hs)
    (⟨_, (d.point_mem e).mpr hm⟩ : inside e σ M)
  refine h₀.trans ?_
  rw [leviSpaceOf_relativeRoots]
  simp only [point_apply, Int.cast_eq_zero, zeros]

end Direction

variable {e} {Q : Finset (ambient e σ)}

theorem exists_positive (S : Set D.I) (v : ambient e σ) :
    ∃ d : Direction σ, posSet (relativeRoots e σ S) v = d.positive e S ∧
      ∀ i, i ∈ d.zeros ↔ ⟪relativeRoot e σ i, v⟫ = 0 := by
  obtain ⟨d, hp, hz⟩ := exists_direction e v
  refine ⟨d, ?_, fun i => by rw [inner_relativeRoot, hz]⟩
  ext r
  rw [Direction.positive, mem_posSet_iff, mem_posSet_iff]
  refine and_congr_right fun hr => ?_
  obtain ⟨i, _, rfl⟩ := (mem_relativeRoots e).mp hr
  rw [inner_relativeRoot, inner_relativeRoot, Direction.point_apply, Int.cast_pos, hp]

/-- Every face can be represented by a fixed integral cocharacter. -/
theorem faces_iff : Q ∈ faces (relativeRoots e σ S) (inside e σ M) ↔
    ∃ d : Direction σ, M ⊆ d.zeros ∧ Q = d.positive e S := by
  constructor
  · intro hQ
    obtain ⟨v, hv, rfl⟩ := mem_faces_iff.mp hQ
    obtain ⟨d, heq, hz⟩ := exists_positive S v
    refine ⟨d, fun i hi => (hz i).mpr ?_, heq⟩
    rw [inner_relativeRoot]
    exact hv.1 _ ⟨i, hi, rfl⟩
  · rintro ⟨d, hm, rfl⟩
    exact d.positive_face e hm _

/-- For a chamber, the integral direction cuts out the given Levi exactly. -/
theorem parabolics_iff (h : InvariantCut σ M) (hs : M ⊆ S) :
    Q ∈ parabolics (relativeRoots e σ S) (inside e σ M) ↔
      ∃ d : Direction σ, S ∩ d.zeros = M ∧ Q = d.positive e S := by
  constructor
  · intro hQ
    obtain ⟨v, hv, rfl⟩ := mem_parabolics_iff.mp hQ
    obtain ⟨d, heq, hz⟩ := exists_positive S v
    refine ⟨d, ?_, heq⟩
    ext i
    by_cases hi : i ∈ S
    · have hmem := (mem_relativeRoots e (σ := σ) (S := S)).mpr ⟨i, hi, rfl⟩
      rw [Set.mem_inter_iff, and_iff_right hi, hz, hv.inner_eq_zero_iff hmem, h.restrictedRoot_zero]
    · simp [hi, show i ∉ M from fun hh => hi (hs hh)]
  · rintro ⟨d, hz, rfl⟩
    exact d.positive_chamber e h hz

end Langlands.Endoscopy.Weighted.InvariantCut
