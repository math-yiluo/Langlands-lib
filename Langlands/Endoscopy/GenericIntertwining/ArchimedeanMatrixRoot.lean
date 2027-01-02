import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayEntry

/-! # Lifting an ambient matrix formula from its root coordinate -/
noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.GroupScheme.SplitExistence
open Langlands.Shimura SmoothModel SmoothModel.Wall
open scoped _root_.Matrix Classical

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {K : Type} [RCLike K] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {m : ℕ} [IsModuleTopology ℝ (Matrix (Fin m) (Fin m) K)]
  {R : RealReductiveGroup (Matrix (Fin m) (Fin m) K) G} {S : ParabolicPair R}
  {δ : Module.Dual ℝ S.splitPart}

local notation "Mat" => Matrix (Fin m) (Fin m) K

/-- A continuous matrix representation with an upper root coordinate.
Membership in the image of the reductive group is deduced from these data. -/
structure MatrixRoot (S : ParabolicPair R) (δ : Module.Dual ℝ S.splitPart) where
  matrix : SL2.G K → Mat
  one : matrix 1 = 1
  mul : ∀ g k, matrix (g * k) = matrix g * matrix k
  continuous : Continuous matrix
  unitary : ∀ g : SL2.G K, g.valᴴ * g.val = 1 → R.dagger (matrix g) * matrix g = 1
  dagger : ∀ z, R.dagger (matrix (sl2Upper z)) = matrix (sl2Lower (star z))
  read : Mat →ₗ[K] K
  detects : ∀ X ∈ S.raySpace δ, read X = 0 → X = 0
  upper : ∀ z, read (matrix (sl2Upper z)) = z
  exponential : ∀ X ∈ S.raySpace δ, matrix (sl2Upper (read X)) = NormedSpace.exp X

namespace MatrixRoot

variable (q : MatrixRoot S δ) (hr : δ ∈ S.rootDirections.roots)
  (hc : ∀ z : K, ∀ X ∈ R.lieAlgebra, z • X ∈ R.lieAlgebra)

include hr hc in
private theorem upper_mem (z : K) : ∃ g : G, (R.toUnits g).val = q.matrix (sl2Upper z) := by
  obtain ⟨β, hβ, rfl⟩ := hr
  have hle : S.rootSpace β ≤ S.raySpace (S.rootRay β) :=
    le_iSup₂_of_le β (S.mem_rayRoots.mpr ⟨hβ, rfl⟩) le_rfl
  obtain ⟨X, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.2
  have hn' : q.read X ≠ 0 := fun he => hn (q.detects X (hle hx) he)
  let Y := (z / q.read X) • X
  have hy : Y ∈ S.raySpace (S.rootRay β) := by
    obtain ⟨hl, he⟩ := S.mem_rootSpace.mp hx
    refine hle (S.mem_rootSpace.mpr ⟨hc _ _ hl, fun H => ?_⟩)
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, he, smul_comm]
  have hz : q.read Y = z := by unfold Y; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn']
  refine ⟨R.exp ⟨Y, S.raySpace_le_lie _ hy⟩, ?_⟩
  rw [R.coe_toUnits_exp, ← hz, q.exponential Y hy]

include hr hc in
theorem mem (k : SL2.G K) : ∃ g : G, (R.toUnits g).val = q.matrix k := by
  refine Matrix.SL2.transvection_induction (fun k => ∃ g : G, (R.toUnits g).val = q.matrix k)
    (fun i j hij z => ?_) (fun a b ha hb => ?_) k
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · have he : Matrix.SpecialLinearGroup.transvection hij z = sl2Upper z := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        rw [Matrix.SpecialLinearGroup.transvection_coe]
        fin_cases i <;> fin_cases j <;> simp [sl2Upper]
      rw [he]
      exact q.upper_mem hr hc z
    · have he : Matrix.SpecialLinearGroup.transvection hij z = sl2Lower z := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        rw [Matrix.SpecialLinearGroup.transvection_coe]
        fin_cases i <;> fin_cases j <;> simp [sl2Lower]
      obtain ⟨g, hg⟩ := q.upper_mem hr hc (star z)
      obtain ⟨g', hg'⟩ := R.dagger_mem_range g
      refine ⟨g', ?_⟩
      rw [he, hg', AlgebraInvolution.units_val, hg, q.dagger, star_star]
    · exact (hij rfl).elim
  · obtain ⟨g, hg⟩ := ha
    obtain ⟨h, hh⟩ := hb
    exact ⟨g * h, by rw [map_mul, Units.val_mul, hg, hh, q.mul]⟩

/-- The map to the given group determined by the ambient formula. -/
def lift (hr : δ ∈ S.rootDirections.roots)
    (hc : ∀ z : K, ∀ X ∈ R.lieAlgebra, z • X ∈ R.lieAlgebra) : SL2.G K →ₜ* G :=
  let f : SL2.G K →* G := {
    toFun := fun k => (q.mem hr hc k).choose
    map_one' := R.toUnits_injective (Units.ext (by
      rw [(q.mem hr hc 1).choose_spec, map_one, Units.val_one, q.one]))
    map_mul' := fun a b => R.toUnits_injective (Units.ext (by
      rw [(q.mem hr hc (a * b)).choose_spec, map_mul, Units.val_mul,
        (q.mem hr hc a).choose_spec, (q.mem hr hc b).choose_spec, q.mul])) }
  { f with
    continuous_toFun := by
      have hv : Continuous (fun k => (R.toUnits (f k)).val) := by
        have he : (fun k => (R.toUnits (f k)).val) = q.matrix :=
          funext fun k => (q.mem hr hc k).choose_spec
        rw [he]
        exact q.continuous
      apply R.isEmbedding.continuous_iff.mpr
      refine Units.continuous_iff.mpr ⟨hv, ?_⟩
      have he : (fun k => (R.toUnits (f k)).inv) = (fun k => (R.toUnits (f k⁻¹)).val) := by
        funext k
        rw [map_inv, map_inv]
        rfl
      change Continuous (fun k => (R.toUnits (f k)).inv)
      rw [he]
      exact hv.comp continuous_inv }

theorem lift_val (k : SL2.G K) : (R.toUnits (q.lift hr hc k)).val = q.matrix k :=
  (q.mem hr hc k).choose_spec

def coordinate : RayCoordinate S δ (q.lift hr hc) where
  read := q.read
  detects := q.detects
  upper z := by rw [lift_val, q.upper]
  exponential X hx := by rw [lift_val, q.exponential X hx]

theorem images : RootImages (q.lift hr hc).toMonoidHom (S.rayExp δ) (S.rayExp (-δ)) :=
  (q.coordinate hr hc).images hr hc fun z => by rw [lift_val, lift_val, q.dagger]

theorem compact (k : SL2.G K) (hk : k.valᴴ * k.val = 1) : q.lift hr hc k ∈ R.maximalCompact := by
  rw [R.mem_maximalCompact_iff_dagger_mul_self, lift_val]
  exact q.unitary _ hk

end MatrixRoot
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
