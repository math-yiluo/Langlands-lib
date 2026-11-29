import Langlands.GroupTheory.CentralCocycle
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-! # The central cocycle of a restricted product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Function
open NormalizedTwoCocycle.Extension (projection inl sectionMap sectionMap_mul)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]

/-- Local central cocycles sharing their coefficient group and trivial on the chosen levels. -/
structure RestrictedProductCocycleData (K : ∀ i, Subgroup (G i)) (A : Type*) [CommGroup A] where
  localCocycle : ∀ i, CentralTwoCocycle (G i) A
  trivialOn : ∀ (i : ι) (g h : K i), localCocycle i (g.val, h.val) = 1

namespace RestrictedProductCocycleData

variable (D : RestrictedProductCocycleData K A)

private theorem finite_support (x y : Πʳ i, [G i, K i]) :
    HasFiniteMulSupport (fun i => D.localCocycle i (x i, y i)) := by
  apply eventually_cofinite.mp
  filter_upwards [x.eventually, y.eventually] with i hx hy
  exact D.trivialOn i ⟨x i, hx⟩ ⟨y i, hy⟩

/-- The finite product of local cocycle values on two restricted families. -/
def cocycle : CentralTwoCocycle (Πʳ i, [G i, K i]) A where
  toFun p := ∏ᶠ i, D.localCocycle i (p.1 i, p.2 i)
  cocycle g h j := by
    change (∏ᶠ i, D.localCocycle i ((g * h) i, j i)) * (∏ᶠ i, D.localCocycle i (g i, h i)) =
      (∏ᶠ i, D.localCocycle i (h i, j i)) * (∏ᶠ i, D.localCocycle i (g i, (h * j) i))
    rw [← finprod_mul_distrib (D.finite_support (g * h) j) (D.finite_support g h),
      ← finprod_mul_distrib (D.finite_support h j) (D.finite_support g (h * j))]
    exact congrArg finprod (funext fun i => (D.localCocycle i).identity (g i) (h i) (j i))
  normalized := by simp

@[simp]
theorem cocycle_apply (g h : Πʳ i, [G i, K i]) :
    D.cocycle (g, h) = ∏ᶠ i, D.localCocycle i (g i, h i) := rfl

/-- The homomorphic local section on an integral level in normalized coordinates. -/
def levelLift (i : ι) : K i →* (D.localCocycle i).Extension where
  toFun g := sectionMap (D.localCocycle i) g.val
  map_one' := rfl
  map_mul' g h := by
    change sectionMap (D.localCocycle i) (g.val * h.val) =
      sectionMap (D.localCocycle i) g.val * sectionMap (D.localCocycle i) h.val
    rw [sectionMap_mul, D.trivialOn, map_one, one_mul]

/-- The subgroup used in the restricted product of the local covering groups. -/
def liftedLevel (i : ι) : Subgroup (D.localCocycle i).Extension := (D.levelLift i).range

@[simp]
theorem mem_liftedLevel_iff (i : ι) (x : (D.localCocycle i).Extension) :
    x ∈ D.liftedLevel i ↔ x.left = 1 ∧ x.right ∈ K i := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨rfl, g.property⟩
  · rintro ⟨hx, hright⟩
    exact ⟨⟨x.right, hright⟩, NormalizedTwoCocycle.Extension.ext hx.symm rfl⟩

/-- The restricted product of the local covering groups, before multiplying its central coordinates. -/
abbrev RestrictedLocalCovers := Πʳ i, [(D.localCocycle i).Extension, D.liftedLevel i]

/-- Componentwise projection to the restricted product of the local base groups. -/
def baseCoordinates : D.RestrictedLocalCovers →* (Πʳ i, [G i, K i]) where
  toFun x := ⟨fun i => (x i).right, x.eventually.mono fun i h => ((D.mem_liftedLevel_iff i _).mp h).2⟩
  map_one' := by ext i; rfl
  map_mul' _ _ := by ext i; rfl

private theorem finite_coefficient_support (x : D.RestrictedLocalCovers) :
    HasFiniteMulSupport (fun i => (x i).left) :=
  eventually_cofinite.mp (x.eventually.mono fun i h => ((D.mem_liftedLevel_iff i _).mp h).1)

/-- Multiply the finitely supported coefficient coordinates and keep the base family. -/
def coverMap : D.RestrictedLocalCovers →* D.cocycle.Extension where
  toFun x := ⟨∏ᶠ i, (x i).left, D.baseCoordinates x⟩
  map_one' := by
    apply NormalizedTwoCocycle.Extension.ext
    · change (∏ᶠ _ : ι, (1 : A)) = 1
      simp
    · exact D.baseCoordinates.map_one
  map_mul' x y := by
    apply NormalizedTwoCocycle.Extension.ext
    · change (∏ᶠ i, (x i).left * (y i).left *
        D.localCocycle i ((x i).right, (y i).right)) =
        (∏ᶠ i, (x i).left) * (∏ᶠ i, (y i).left) * D.cocycle (D.baseCoordinates x, D.baseCoordinates y)
      have hm : HasFiniteMulSupport (fun i => (x i).left * (y i).left) :=
        (D.finite_coefficient_support x).mul (D.finite_coefficient_support y)
      rw [← finprod_mul_distrib (D.finite_coefficient_support x) (D.finite_coefficient_support y),
        D.cocycle_apply, ← finprod_mul_distrib hm
          (D.finite_support (D.baseCoordinates x) (D.baseCoordinates y))]
      rfl
    · exact D.baseCoordinates.map_mul x y

@[simp]
theorem coverMap_left (x : D.RestrictedLocalCovers) : (D.coverMap x).left = ∏ᶠ i, (x i).left := rfl

@[simp]
theorem coverMap_right_apply (x : D.RestrictedLocalCovers) (i : ι) :
    (D.coverMap x).right i = (x i).right := rfl

@[simp]
theorem projection_comp_coverMap :
    (projection D.cocycle).comp D.coverMap = D.baseCoordinates := rfl

/-- The kernel consists of central families whose total coefficient is one. -/
theorem mem_ker_coverMap_iff (x : D.RestrictedLocalCovers) :
    x ∈ D.coverMap.ker ↔ (∀ i, (x i).right = 1) ∧ (∏ᶠ i, (x i).left) = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    exact ⟨fun i => congrArg (fun y : D.cocycle.Extension => y.right i) h,
      congrArg NormalizedTwoCocycle.Extension.left h⟩
  · rintro ⟨hbase, hprod⟩
    apply NormalizedTwoCocycle.Extension.ext hprod
    apply RestrictedProduct.ext
    exact hbase

theorem ker_coverMap_le_center : D.coverMap.ker ≤ Subgroup.center D.RestrictedLocalCovers := by
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply RestrictedProduct.ext
  intro i
  change y i * x i = x i * y i
  have hi : x i = inl (D.localCocycle i) (x i).left :=
    NormalizedTwoCocycle.Extension.ext rfl (((D.mem_ker_coverMap_iff x).mp hx).1 i)
  rw [hi]
  exact Subgroup.mem_center_iff.mp ((D.localCocycle i).inl_mem_center (x i).left) (y i)

theorem coverMap_surjective [Nonempty ι] : Surjective D.coverMap := by
  classical
  intro x
  obtain ⟨v⟩ := ‹Nonempty ι›
  let y : D.RestrictedLocalCovers :=
    ⟨fun i => ⟨if i = v then x.left else 1, x.right i⟩, by
      filter_upwards [x.right.eventually, eventually_cofinite_ne v] with i hi hv
      exact (D.mem_liftedLevel_iff i _).mpr ⟨ite_eq_right hv, hi⟩⟩
  refine ⟨y, NormalizedTwoCocycle.Extension.ext ?_ ?_⟩
  · change (∏ᶠ i, if i = v then x.left else 1) = x.left
    rw [finprod_eq_single _ v fun i hi => ite_eq_right hi, ite_eq_left rfl]
  · apply RestrictedProduct.ext
    intro i
    rfl

/-- The cocycle extension is the quotient by central families of product one. -/
def quotientCoverEquiv [Nonempty ι] :
    D.RestrictedLocalCovers ⧸ D.coverMap.ker ≃* D.cocycle.Extension :=
  QuotientGroup.quotientKerEquivOfSurjective D.coverMap D.coverMap_surjective

section Local

variable [DecidableEq ι]

/-- The local cover included at one place in the adelic extension. -/
def localEmbedding (i : ι) : (D.localCocycle i).Extension →* D.cocycle.Extension :=
  D.coverMap.comp (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i)

@[simp]
theorem localEmbedding_left (i : ι) (x : (D.localCocycle i).Extension) :
    (D.localEmbedding i x).left = x.left := by
  change (∏ᶠ j, (RestrictedProduct.mulSingle D.liftedLevel i x j).left) = x.left
  rw [finprod_eq_single _ i]
  · rw [RestrictedProduct.mulSingle_eq_same]
  · intro j hj
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]
    rfl

@[simp]
theorem localEmbedding_right (i : ι) (x : (D.localCocycle i).Extension) :
    (D.localEmbedding i x).right = RestrictedProduct.mulSingle K i x.right := by
  ext j
  change (RestrictedProduct.mulSingle D.liftedLevel i x j).right = RestrictedProduct.mulSingle K i x.right j
  by_cases h : j = i
  · subst j
    rw [RestrictedProduct.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, RestrictedProduct.mulSingle_eq_of_ne _ _ h]
    rfl

theorem localEmbedding_injective (i : ι) : Injective (D.localEmbedding i) := by
  intro x y h
  apply NormalizedTwoCocycle.Extension.ext
  · simpa using congrArg NormalizedTwoCocycle.Extension.left h
  · simpa [RestrictedProduct.mulSingle_inj] using congrArg NormalizedTwoCocycle.Extension.right h

@[simp]
theorem localEmbedding_inl (i : ι) (a : A) :
    D.localEmbedding i (inl (D.localCocycle i) a) = inl D.cocycle a := by
  apply NormalizedTwoCocycle.Extension.ext <;> simp

end Local

end RestrictedProductCocycleData

end Langlands.KazhdanPatterson
