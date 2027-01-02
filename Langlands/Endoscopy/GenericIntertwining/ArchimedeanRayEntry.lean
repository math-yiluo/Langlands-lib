import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAbsoluteRay
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberCartan

/-! # Detecting a matrix ray by a single linear coordinate -/
noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.GroupScheme.SplitExistence
open ClassicalTits ClassicalWeight ClassicalAdjoint SmoothModel SmoothModel.Wall
open scoped _root_.Matrix Classical Pointwise

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {K : Type} [RCLike K] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : ℕ} {κ : Kind} {L : Levi κ n}

section Support

variable [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R} (J : RootModel L S) (hL : L.Standard) (h : L.splitCenter = ⊤)
  {α : Lattice n} (ha : α ∈ positive κ n ∪ -positive κ n)

include hL h ha in
/-- Every occupied entry on the ray gives the same strict sign tests on the lattice. -/
theorem RootModel.ray_entry_pos {X : Matrix (Coord κ n) (Coord κ n) K}
    (hx : X ∈ S.raySpace (J.absoluteRay α)) {i j : Coord κ n} (hne : X i j ≠ 0)
    (y : Lattice n) : 0 < dotProduct α y ↔ exponent κ y j < exponent κ y i := by
  obtain ⟨β, hb, Y, hy, hn⟩ : ∃ β ∈ S.rayRoots (J.absoluteRay α),
      ∃ Y ∈ S.rootSpace β, Y i j ≠ 0 := by
    by_contra! hz
    have hz' : S.raySpace (J.absoluteRay α) ≤ LinearMap.ker (Matrix.entryLinearMap ℝ K i j) :=
      iSup₂_le fun β hb Y hy => LinearMap.mem_ker.mpr (hz β hb Y hy)
    exact hne (LinearMap.mem_ker.mp (hz' hx))
  obtain ⟨hr, he⟩ := S.mem_rayRoots.mp hb
  obtain ⟨hr', c, hc, he'⟩ := J.absoluteRoot hL h ha
  have hm : y ∈ L.splitCenter := by rw [h]; trivial
  have hf := congrArg (fun M : Matrix (Coord κ n) (Coord κ n) K => M i j)
    ((S.mem_rootSpace.mp hy).2 (J.matrices.eval y))
  rw [J.matrices.coe_eval hm, splitMatrix, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, Algebra.smul_def, mul_comm (Y i j), ← sub_mul,
    ← map_sub] at hf
  have hv := (algebraMap ℝ K).injective (mul_right_cancel₀ hn hf)
  have e := S.rootRay_pos hr (J.matrices.eval y)
  rw [he, RootModel.absoluteRay, S.rootRay_pos hr', he', mul_pos_iff_of_pos_left hc,
    ← hv, sub_pos, Int.cast_lt, Int.cast_pos] at e
  exact e

end Support

variable {m : ℕ} [IsModuleTopology ℝ (Matrix (Fin m) (Fin m) K)]
  {R : RealReductiveGroup (Matrix (Fin m) (Fin m) K) G} {S : ParabolicPair R}
  {δ : Module.Dual ℝ S.splitPart} {ι : SL2.G K →ₜ* G}

local notation "Mat" => Matrix (Fin m) (Fin m) K

/-- A linear functional separating zero on the ray and extracting the
upper parameter on the group. -/
structure RayCoordinate (S : ParabolicPair R) (δ : Module.Dual ℝ S.splitPart)
    (ι : SL2.G K →ₜ* G) where
  read : Mat →ₗ[K] K
  detects : ∀ X ∈ S.raySpace δ, read X = 0 → X = 0
  upper : ∀ z, read (R.toUnits (ι (sl2Upper z))).val = z
  exponential : ∀ X ∈ S.raySpace δ, (R.toUnits (ι (sl2Upper (read X)))).val = NormedSpace.exp X

namespace RayCoordinate

variable (q : RayCoordinate S δ ι) (hr : δ ∈ S.rootDirections.roots)
  (hc : ∀ z : K, ∀ X ∈ R.lieAlgebra, z • X ∈ R.lieAlgebra)

include hr hc in
theorem onto (z : K) : ∃ X ∈ S.raySpace δ, q.read X = z := by
  obtain ⟨β, hβ, rfl⟩ := hr
  have hle : S.rootSpace β ≤ S.raySpace (S.rootRay β) :=
    le_iSup₂_of_le β (S.mem_rayRoots.mpr ⟨hβ, rfl⟩) le_rfl
  obtain ⟨X, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.2
  have hn' : q.read X ≠ 0 := fun he => hn (q.detects X (hle hx) he)
  refine ⟨(z / q.read X) • X, hle ?_, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn']⟩
  obtain ⟨hl, he⟩ := S.mem_rootSpace.mp hx
  refine S.mem_rootSpace.mpr ⟨hc _ _ hl, fun H => ?_⟩
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, he, smul_comm]

include q hr hc in
theorem range_upper : Set.range (fun z => ι (sl2Upper z)) = S.rayExp δ := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨X, hx, rfl⟩ := q.onto hr hc z
    refine ⟨⟨_, S.raySpace_le_lie _ hx⟩, hx, R.toUnits_injective (Units.ext ?_)⟩
    rw [R.coe_toUnits_exp]
    exact (q.exponential X hx).symm
  · rintro ⟨X, hx, rfl⟩
    refine ⟨q.read X.val, R.toUnits_injective (Units.ext ?_)⟩
    rw [R.coe_toUnits_exp]
    exact q.exponential _ hx

include q hr hc in
theorem images (hd : ∀ z : K, R.dagger (R.toUnits (ι (sl2Upper z))).val =
    (R.toUnits (ι (sl2Lower (star z)))).val) :
    RootImages ι.toMonoidHom (S.rayExp δ) (S.rayExp (-δ)) := by
  refine ⟨?_, q.range_upper hr hc, ?_⟩
  · have hread : Continuous (fun g : G => q.read (R.toUnits g).val) :=
      (q.read.restrictScalars ℝ).continuous_of_finiteDimensional.comp
        (Units.continuous_val.comp R.isEmbedding.continuous)
    apply Topology.IsEmbedding.of_comp (ι.continuous.comp SL2.continuous_sl2Upper) hread
    convert Topology.IsEmbedding.id (X := K) using 1
    exact funext q.upper
  · have he (z : K) : R.cartan (ι (sl2Upper z)) = ι (sl2Lower (-star z)) := by
      have hi : sl2Lower (-star z) = (sl2Lower (star z))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        ext i j
        change ((sl2Lower (-star z)).val * (sl2Lower (star z)).val) i j = (1 : Matrix (Fin 2) (Fin 2) K) i j
        fin_cases i <;> fin_cases j <;> simp [sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]
      apply R.toUnits_injective
      rw [hi, map_inv, map_inv, R.toUnits_cartan, R.cartanUnits_apply, inv_inj]
      exact Units.ext (hd z)
    rw [← RootBases.cartan_ray, ← q.range_upper hr hc, ← Set.range_comp]
    ext g
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨-star z, by simp [Function.comp, he]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨-star z, (he z).symm⟩

end RayCoordinate
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
