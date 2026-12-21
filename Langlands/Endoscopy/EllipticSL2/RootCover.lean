import Langlands.Endoscopy.EllipticSL2.Chi

/-! # The double cover of the norm-one torus for the root orbit {2, -2} -/

noncomputable section

open Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d : F}

/-- The ground-field norms and their image in the extension are kept distinct. -/
def normSubgroup (d : F) : Subgroup Fˣ := (Units.map (Algebra.norm F (S := Extension d))).range

def scalarNorms (d : F) : Subgroup (Extension d)ˣ := (normSubgroup d).map (scalarUnits d)

/-- Projection from the symmetric orbit cover. -/
def orbitProjection (d : F) : ((Extension d)ˣ ⧸ scalarNorms d) →* Torus d :=
  QuotientGroup.lift _ (hilbertMap d) (by
    rintro _ ⟨u, _, rfl⟩
    exact MonoidHom.mem_ker.mpr (hilbertMap_scalarUnits u))

/-- The pullback along the root `z ↦ z²`. -/
def rootCover (d : F) : Subgroup (Torus d × ((Extension d)ˣ ⧸ scalarNorms d)) where
  carrier := {p | orbitProjection d p.2 = p.1 ^ 2}
  one_mem' := by change orbitProjection d 1 = 1 ^ 2; simp
  mul_mem' := by
    intro p q hp hq
    change orbitProjection d (p.2 * q.2) = (p.1 * q.1) ^ 2
    rw [map_mul, hp, hq, mul_pow]
  inv_mem' := by
    intro p hp
    change orbitProjection d (p.2)⁻¹ = (p.1⁻¹) ^ 2
    rw [map_inv, hp, inv_pow]

def rootProjection (d : F) : rootCover d →* Torus d :=
  (MonoidHom.fst _ _).comp (rootCover d).subtype

/-- Lift the torus element by its own class in the extension. -/
def rootSection (d : F) : Torus d →* rootCover d where
  toFun z := ⟨(z, QuotientGroup.mk z.val), hilbertMap_torus z⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem rootProjection_section (z : Torus d) :
    rootProjection d (rootSection d z) = z := rfl

/-- The scalar classes act on the fibres. -/
def rootKernel (d : F) : Fˣ →* rootCover d where
  toFun u := ⟨(1, QuotientGroup.mk (scalarUnits d u)), by
    change hilbertMap d (scalarUnits d u) = 1 ^ 2
    rw [hilbertMap_scalarUnits, one_pow]⟩
  map_one' := by
    apply Subtype.ext
    change (1, (QuotientGroup.mk (scalarUnits d 1) : (Extension d)ˣ ⧸ scalarNorms d)) = (1, 1)
    rw [map_one]; rfl
  map_mul' u v := by
    apply Subtype.ext
    change (1, (QuotientGroup.mk (scalarUnits d (u * v)) : (Extension d)ˣ ⧸ scalarNorms d)) =
      (1 * 1, QuotientGroup.mk (scalarUnits d u) * QuotientGroup.mk (scalarUnits d v))
    rw [map_mul, one_mul]; rfl

@[simp] theorem rootProjection_kernel (u : Fˣ) : rootProjection d (rootKernel d u) = 1 := rfl

theorem rootKernel_eq_one_iff (u : Fˣ) : rootKernel d u = 1 ↔ u ∈ normSubgroup d := by
  have hi : Function.Injective (scalarUnits d) := by
    intro x y h
    exact Units.ext ((algebraMap F (Extension d)).injective (congrArg Units.val h))
  constructor
  · intro h
    have h' : (QuotientGroup.mk (scalarUnits d u) : (Extension d)ˣ ⧸ scalarNorms d) = 1 :=
      congrArg (fun p : rootCover d => p.val.2) h
    obtain ⟨v, hv, hvu⟩ := (QuotientGroup.eq_one_iff _).mp h'
    exact (hi hvu) ▸ hv
  · intro h
    exact Subtype.ext (Prod.ext rfl ((QuotientGroup.eq_one_iff _).mpr ⟨u, h, rfl⟩))

def rootKernelQuotient (d : F) : (Fˣ ⧸ normSubgroup d) →* rootCover d :=
  QuotientGroup.lift _ (rootKernel d) (fun u hu => (rootKernel_eq_one_iff u).mpr hu)

/-- Splitting coordinates before identifying the norm quotient with signs. -/
def rootCoordinates (d : F) : (Torus d × (Fˣ ⧸ normSubgroup d)) →* rootCover d where
  toFun p := rootSection d p.1 * rootKernelQuotient d p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    exact mul_mul_mul_comm (rootSection d p.1) (rootSection d q.1)
      (rootKernelQuotient d p.2) (rootKernelQuotient d q.2)

@[simp] theorem rootCoordinates_mk (z : Torus d) (u : Fˣ) :
    rootCoordinates d (z, QuotientGroup.mk u) = rootSection d z * rootKernel d u := rfl

variable [CharZero F]

theorem rootCoordinates_bijective (d : F) : Function.Bijective (rootCoordinates d) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨z, q⟩ h
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rw [rootCoordinates_mk] at h
    have he := congrArg (rootProjection d) h
    simp only [map_mul, rootProjection_section, rootProjection_kernel, mul_one, map_one] at he
    subst z
    rw [map_one, one_mul, rootKernel_eq_one_iff] at h
    exact Prod.ext rfl ((QuotientGroup.eq_one_iff _).mpr h)
  · rintro ⟨⟨z, q⟩, h⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change hilbertMap d x = z ^ 2 at h
    obtain ⟨u, hu⟩ := (hilbertMap_eq_one_iff (d := d) (x / z.val)).mp (by
      rw [map_div, hilbertMap_torus, h, div_self'])
    refine ⟨(z, QuotientGroup.mk u), Subtype.ext (Prod.ext (mul_one z) ?_)⟩
    change (QuotientGroup.mk (z.val * scalarUnits d u) : (Extension d)ˣ ⧸ scalarNorms d) =
      QuotientGroup.mk x
    rw [hu, mul_div_cancel]

def rootEquiv (d : F) : (Torus d × (Fˣ ⧸ normSubgroup d)) ≃* rootCover d :=
  MulEquiv.ofBijective _ (rootCoordinates_bijective d)

theorem rootCover_cases (p : rootCover d) :
    ∃ (z : Torus d) (u : Fˣ), rootSection d z * rootKernel d u = p := by
  obtain ⟨⟨z, q⟩, rfl⟩ := (rootEquiv d).surjective p
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨z, u, rfl⟩

variable [Fact (¬ IsSquare d)]

/-- Local splitting with signs given by the quadratic norm character. -/
def rootSplit (hl : LocalClasses d) : rootCover d ≃* Torus d × ℤˣ :=
  (rootEquiv d).symm.trans ((MulEquiv.refl _).prodCongr (Classical.choose hl.1))

theorem rootSplit_fst (hl : LocalClasses d) (p : rootCover d) :
    (rootSplit hl p).1 = rootProjection d p := by
  obtain ⟨⟨z, q⟩, rfl⟩ := (rootEquiv d).surjective p
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  rw [rootSplit, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  change z = rootProjection d (rootSection d z * rootKernel d u)
  simp

theorem rootSplit_snd (hl : LocalClasses d) (z : Torus d) (u : Fˣ) :
    (((rootSplit hl (rootSection d z * rootKernel d u)).2 : ℤ) : ℂ) = normWeight d (u : F) := by
  change (((rootSplit hl (rootEquiv d (z, QuotientGroup.mk u))).2 : ℤ) : ℂ) = _
  rw [rootSplit, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, normWeight_unit]
  exact Classical.choose_spec hl.1 u

end Langlands.Endoscopy.EllipticSL2
