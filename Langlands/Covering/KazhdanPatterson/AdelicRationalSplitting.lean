import Langlands.Covering.KazhdanPatterson.AdelicCocycle

/-! # Descent from a common central extension to the rational diagonal -/

namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

open Filter Function
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData K A) {W Q : Type*} [Group W] [Group Q]

/-- Points whose local images lie in the lifted levels at almost all indices. -/
def levelDomain (f : ∀ i, W →* (D.localCocycle i).Extension) : Subgroup W where
  carrier := {w | ∀ᶠ i in cofinite, f i w ∈ D.liftedLevel i}
  one_mem' := by
    change ∀ᶠ i in cofinite, f i 1 ∈ D.liftedLevel i
    exact Eventually.of_forall fun i => by
      rw [map_one]
      exact one_mem _
  mul_mem' := by
    intro u v hx hy
    change ∀ᶠ i in cofinite, f i u ∈ D.liftedLevel i at hx
    change ∀ᶠ i in cofinite, f i v ∈ D.liftedLevel i at hy
    change ∀ᶠ i in cofinite, f i (u * v) ∈ D.liftedLevel i
    filter_upwards [hx, hy] with i hi hj
    rw [map_mul]
    exact mul_mem hi hj
  inv_mem' := by
    intro u hx
    change ∀ᶠ i in cofinite, f i u ∈ D.liftedLevel i at hx
    change ∀ᶠ i in cofinite, f i u⁻¹ ∈ D.liftedLevel i
    filter_upwards [hx] with i hi
    rw [map_inv]
    exact inv_mem hi

/-- Checking almost-everywhere level membership on generators suffices. -/
theorem eventually_liftedLevel_of_generators (f : ∀ i, W →* (D.localCocycle i).Extension)
    {S : Set W} (hgen : Subgroup.closure S = ⊤)
    (hS : ∀ w ∈ S, ∀ᶠ i in cofinite, f i w ∈ D.liftedLevel i) (w : W) :
    ∀ᶠ i in cofinite, f i w ∈ D.liftedLevel i := by
  have hle : Subgroup.closure S ≤ D.levelDomain f := by
    rw [Subgroup.closure_le]
    exact hS
  rw [hgen] at hle
  exact hle (Subgroup.mem_top w)

/-- A family of homomorphisms satisfying the level condition gives a restricted lift. -/
def restrictedLift (f : ∀ i, W →* (D.localCocycle i).Extension)
    (hf : ∀ w, ∀ᶠ i in cofinite, f i w ∈ D.liftedLevel i) : W →* D.RestrictedLocalCovers where
  toFun w := ⟨fun i => f i w, hf w⟩
  map_one' := by
    apply RestrictedProduct.ext
    exact fun i => map_one (f i)
  map_mul' u v := by
    apply RestrictedProduct.ext
    exact fun i => map_mul (f i) u v

@[simp]
theorem restrictedLift_apply (f : ∀ i, W →* (D.localCocycle i).Extension)
    (hf : ∀ w, ∀ᶠ i in cofinite, f i w ∈ D.liftedLevel i) (w : W) (i : ι) :
    D.restrictedLift f hf w i = f i w := rfl

variable (q : W →* Q) (d : Q →* (Πʳ i, [G i, K i])) (f : W →* D.RestrictedLocalCovers)

/-- Reciprocity on kernel generators makes the composed local lift kill the entire kernel. -/
theorem ker_le_ker_coverMap_comp (hproj : D.baseCoordinates.comp f = d.comp q)
    {S : Set W} (hgen : Subgroup.closure S = q.ker)
    (hrec : ∀ w ∈ S, (∏ᶠ i, (f w i).left) = 1) :
    q.ker ≤ (D.coverMap.comp f).ker := by
  rw [← hgen, Subgroup.closure_le]
  intro w hw
  have hq : q w = 1 := MonoidHom.mem_ker.mp (hgen ▸ Subgroup.subset_closure hw)
  have hp : D.baseCoordinates (f w) = 1 := by
    change (D.baseCoordinates.comp f) w = 1
    rw [hproj, MonoidHom.comp_apply, hq, map_one]
  change f w ∈ D.coverMap.ker
  refine (D.mem_ker_coverMap_iff (f w)).mpr ⟨fun i => ?_, hrec w hw⟩
  exact congrArg (fun a : Πʳ j, [G j, K j] => a i) hp

variable (hq : Surjective q) (hker : q.ker ≤ (D.coverMap.comp f).ker)

/-- Descend the restricted family of lifts by the kernel of the common projection. -/
noncomputable def diagonalLift : Q →* D.cocycle.Extension :=
  (QuotientGroup.lift q.ker (D.coverMap.comp f) hker).comp
    (QuotientGroup.quotientKerEquivOfSurjective q hq).symm.toMonoidHom

@[simp]
theorem diagonalLift_apply_projection (w : W) :
    D.diagonalLift q f hq hker (q w) = D.coverMap (f w) := by
  let p := QuotientGroup.quotientKerEquivOfSurjective q hq
  have he : p (QuotientGroup.mk w) = q w := rfl
  change QuotientGroup.lift q.ker (D.coverMap.comp f) hker (p.symm (q w)) = _
  rw [← he, p.symm_apply_apply]
  rfl

/-- If the local maps cover the diagonal base map, the descended map lifts that diagonal. -/
theorem projection_diagonalLift (hproj : D.baseCoordinates.comp f = d.comp q) (x : Q) :
    projection D.cocycle (D.diagonalLift q f hq hker x) = d x := by
  obtain ⟨w, rfl⟩ := hq x
  rw [D.diagonalLift_apply_projection]
  exact DFunLike.congr_fun hproj w

theorem diagonalLift_injective (hproj : D.baseCoordinates.comp f = d.comp q) (hd : Injective d) :
    Injective (D.diagonalLift q f hq hker) := by
  intro x y h
  apply hd
  rw [← D.projection_diagonalLift q d f hq hker hproj x,
    ← D.projection_diagonalLift q d f hq hker hproj y, h]

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
