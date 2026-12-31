import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergSupport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergRay
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedPath

/-! # The two-weight fibre on a diagonal unitary ray -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open ArchimedeanClassical
open scoped Classical Pointwise _root_.Matrix

namespace SmoothModel.Wall.Heisenberg

variable {n : ℕ} {L : Levi .linear n} (ht : Twist.unitary.Fits L)
  (hl : Function.Injective L.level) {i j : Fin n} (hij : i < j) (hj : j.rev = j)

local notation "ω" => fun a => restrict L (axis a)

include hij hj in
theorem below_reverse : i < i.rev := by
  rw [Fin.ext_iff, Fin.val_rev] at hj
  rw [Fin.lt_def, Fin.val_rev]
  omega

private theorem positive_diff {a b : Fin n} (hab : a < b) (hne : ω a - ω b ≠ 0) :
    ω a - ω b ∈ positiveWeights L := by
  refine Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨axis a - axis b, ?_, map_sub _ _ _⟩⟩
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩

include ht hl hij hj in
theorem positive_chain : ω i ∈ positiveWeights L ∧ ω i + ω i ∈ positiveWeights L := by
  have hi := below_reverse hij hj
  have h₁ : ω i ≠ 0 := mt (axis_eq_zero ht hl hj i).mp hij.ne
  have h₂ : ω i + ω i ≠ 0 := by
    intro h
    have e := congrFun h (axis i - axis i.rev)
    simp [test_axis ht hl hi.ne] at e
  have h := positive_diff (L := L) hij (by rwa [middle_axis ht hj, sub_zero])
  have g := positive_diff (L := L) hi (by rwa [reversed_axis ht, sub_neg_eq_add])
  rw [middle_axis ht hj, sub_zero] at h
  rw [reversed_axis ht, sub_neg_eq_add] at g
  exact ⟨h,g⟩

variable {β γ : Weight n}

theorem level_double (hL : L.Standard) (hβ : β ∈ positiveWeights L) :
    levelDegree L (β + β) = 2 * levelDegree L β := by
  have h := eval_level_pos hL hβ
  apply Subtype.ext
  change max 1 ((β + β) L.level).natAbs = 2 * max 1 (β L.level).natAbs
  rw [Pi.add_apply]
  omega

include ht hl in
private theorem test_bound (hi : i ≠ i.rev) (hγ : γ ∈ positiveWeights L) :
    γ (axis i - axis i.rev) ≤ 2 := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hγ).2
  obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
  rw [map_sub, Pi.sub_apply]
  change ω a (axis i - axis i.rev) - ω b (axis i - axis i.rev) ≤ 2
  rw [test_axis ht hl hi, test_axis ht hl hi]
  split_ifs <;> omega

private theorem off_center (hγ : γ ∈ positiveWeights L) {y : Lattice n} (hy : y ∉ L.splitCenter) :
    γ y = 0 := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hγ).2
  exact ite_eq_right hy

variable {𝔸 G : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {S : ParabolicPair R}
  {H : Lattice n → S.splitPart} (J : ReadsRoots L H) (hL : L.Standard)
  (e : S.regularElement = H L.level)

local notation "ray" => fun γ => S.rootRay (J.root γ)

include hL e in
theorem double_direction (hs : Submodule.span ℝ (Set.range fun y : L.splitCenter => H y.val) = ⊤)
    (hβ : β ∈ positiveWeights L) (hd : β + β ∈ positiveWeights L) :
    ray (β + β) = ray β := by
  apply LinearMap.ext_on hs
  rintro _ ⟨y,rfl⟩
  have hb := J.levelDegree_ray hL e (Finset.mem_union_left _ hβ) y.property
  have h := J.levelDegree_ray hL e (Finset.mem_union_left _ hd) y.property
  rw [level_double hL hβ, Pi.add_apply] at h
  change ((2 * (levelDegree L β).val : ℕ) : ℝ) * ray (β + β) (H y.val) = _ at h
  push_cast at h
  apply mul_left_cancel₀ (show ((levelDegree L β).val : ℝ) ≠ 0 from
    Nat.cast_ne_zero.mpr (levelDegree L β).pos.ne')
  linarith

include ht hl hL e in
theorem same_direction (hi : i ≠ i.rev) (hβ : ω i ∈ positiveWeights L)
    (hγ : γ ∈ positiveWeights L) (he : ray γ = ray (ω i)) :
    γ = ω i ∨ γ = ω i + ω i := by
  let y := axis i - axis i.rev
  have hy : y ∈ L.splitCenter := test_mem ht hl i
  have h₁ : ω i y = 1 := by rw [test_axis ht hl hi, ite_eq_left rfl]
  have hb := J.levelDegree_ray hL e (Finset.mem_union_left _ hβ) hy
  have hg := J.levelDegree_ray hL e (Finset.mem_union_left _ hγ) hy
  rw [h₁, Int.cast_one] at hb
  change S.rootRay (J.root γ) = S.rootRay (J.root (ω i)) at he
  rw [he] at hg
  have hv : 0 < S.rootRay (J.root (ω i)) (H y) :=
    pos_of_mul_pos_right (by rw [hb]; exact one_pos) (Nat.cast_nonneg (levelDegree L (ω i)).val)
  have hp : 0 < (γ y : ℝ) := hg ▸ mul_pos (by exact_mod_cast (levelDegree L γ).pos) hv
  have hp' : 0 < γ y := by exact_mod_cast hp
  have hbound : γ y ≤ 2 := test_bound ht hl hi hγ
  have hd : ((levelDegree L γ).val : ℝ) = (γ y : ℝ) * (levelDegree L (ω i)).val := by
    apply mul_right_cancel₀ hv.ne'
    rw [mul_assoc, hb, mul_one, hg]
  have hval (x : Lattice n) : γ x = γ y * ω i x := by
    by_cases hx : x ∈ L.splitCenter
    · have ha := J.levelDegree_ray hL e (Finset.mem_union_left _ hβ) hx
      have h := J.levelDegree_ray hL e (Finset.mem_union_left _ hγ) hx
      rw [he, hd, mul_assoc, ha] at h
      exact_mod_cast h.symm
    · rw [off_center hγ hx, off_center hβ hx, mul_zero]
  rcases (show γ y = 1 ∨ γ y = 2 by omega) with h | h
  · left; funext x; rw [hval, h, one_mul]
  · right; funext x; rw [hval, h, two_mul, Pi.add_apply]

end SmoothModel.Wall.Heisenberg

namespace ArchimedeanClassical.PinnedPath

open SmoothModel.Wall.Heisenberg

variable {n : ℕ} {L M N : Levi .linear n} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord .linear n) (Coord .linear n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord .linear n) (Coord .linear n) K) G}
  {S U V : ParabolicPair R} {p q : Signed n} {F : Frame .linear n E G}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q) (e : ℝˣ)
  (ht : Twist.unitary.Fits L) (hl : Function.Injective L.level)
  {i j : Fin n} (hij : i < j) (hj : j.rev = j)

local notation "β" => restrict L (ClassicalTits.axis i)
local notation "D" => Z.grading H e

/-- Direction of the restricted coordinate at `i`, used for the short roots
of the odd unitary system. -/
def unitaryAxisRay (i : Fin n) : Module.Dual ℝ S.splitPart :=
  S.rootRay (Z.root.readsRoots.root (restrict L (ClassicalTits.axis i)))

include ht hl hij hj in
theorem unitary_fibre :
    (D).weights.fibre (Z.unitaryAxisRay i) = {β, β + β} := by
  obtain ⟨hβ,h₂⟩ := positive_chain ht hl hij hj
  have h₁ : β ∈ H.P.P₁ := H.weights.first.symm ▸ hβ
  have hs : β ∈ H.P.support := Finset.mem_union_left _ h₁
  have hp : Z.unitaryAxisRay i ∈ (labeling S).pos (baseLabel S) :=
    ((D).weights.start β hs).mp h₁
  ext γ
  rw [Path.Rays.fibre, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hm,he⟩
    have hγ := ((D).weights.start γ hm).mpr (he.symm ▸ hp)
    rw [H.weights.first] at hγ
    exact same_direction ht hl Z.root.readsRoots Z.hL (Z.root.regular Z.hL)
      (below_reverse hij hj).ne hβ hγ he
  · rintro (rfl | rfl)
    · exact ⟨hs, rfl⟩
    · exact ⟨Finset.mem_union_left _ (H.weights.first.symm ▸ h₂),
        double_direction Z.root.readsRoots Z.hL (Z.root.regular Z.hL)
          (Z.root.spans Z.shape) hβ h₂⟩

variable (φ : ClassicalAdjoint.Parameter L .unitary component) (hφ : φ.Bounded)

theorem unitary_axis_blocks :
    let c := diagonalChain ht hl (below_reverse hij hj).ne hj
    let m := (c.planeCharacter φ.unitaryAngular).weight
    let ε := (c.central ht φ.unitaryAngular (φ.unitaryAngular_bounded hφ)).parity
    (fineSpectrum D ht φ hφ).blocks (Z.unitaryAxisRay i) =
      spectrum (levelDegree L β) m ε ∧
    (fineSpectrum D ht φ hφ).blocks (-Z.unitaryAxisRay i) =
      spectrum (levelDegree L β) (-m) ε := by
  intro c m ε
  have hβ := (positive_chain ht hl hij hj).1
  have h₁ : β ∈ H.P.P₁ := H.weights.first.symm ▸ hβ
  have hp : Z.unitaryAxisRay i ∈ (labeling S).pos (baseLabel S) :=
    ((D).weights.start β (Finset.mem_union_left _ h₁)).mp h₁
  have hf := Z.unitary_fibre H e ht hl hij hj
  have hd := level_double Z.hL hβ
  exact ⟨(c).fine_positive D ht φ hφ hp hf hd, (c).fine_negative D ht φ hφ hp hf hd⟩

end ArchimedeanClassical.PinnedPath
end Langlands.Endoscopy.GenericIntertwining
