import Langlands.Algebra.HarishChandra.RootChartArc

/-!
# Coordinates for a pair of opposite roots
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart

open RankOneSlice
open scoped TensorProduct

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
  [DecidableEq ι] {C : Data k L ι} {i j : ι}

/-- The two indexed root vectors together with the scalar normalizing the
opposite vector in the root triple. -/
structure RootPair (C : Data k L ι) (i j : ι) where
  left_mem : i ∈ C.roots
  right_mem : j ∈ C.roots
  ne : i ≠ j
  weight_neg : C.weight j = -C.weight i
  coroot : L
  coroot_cartan : ∀ l ∈ C.roots, C.basis.repr coroot l = 0
  scale : kˣ
  bracket : ⁅C.basis i, (scale : k) • C.basis j⁆ = coroot
  weight_coroot : linearForm (RingHom.id k) (C.weight i) (C.basis.repr coroot) = 2

namespace RootPair

variable (R : RootPair C i j)

/-- The active exponential directions in the rank-one partial chart. -/
def active (_ : RootPair C i j) : List ι := C.roots.filter (fun l => l ≠ i ∧ l ≠ j)

theorem mem_active (l : ι) : l ∈ R.active ↔ l ∈ C.roots ∧ l ≠ i ∧ l ≠ j := by
  simp [active]

theorem active_nodup : R.active.Nodup := C.nodup.filter _

variable {A : Type*} [CommRing A] [Algebra k A]

def cartanPart (_ : RootPair C i j) (v : ι → A) : ι → A :=
  fun l => if l ∈ C.roots then 0 else v l

def corootCoords : ι → A := algebraMap k A ∘ (C.basis.repr R.coroot)

def parameter (v : ι → A) : A := algebraMap k A (2 : k)⁻¹ * C.weightValue i (R.cartanPart v)

def wallPart (v : ι → A) : ι → A := R.cartanPart v - R.parameter v • R.corootCoords

def oppositeCoord (v : ι → A) : A := algebraMap k A (↑R.scale⁻¹ : k) * v j

omit [Algebra k A] in
@[simp] theorem cartanPart_apply_root (v : ι → A) {l : ι} (hl : l ∈ C.roots) :
    R.cartanPart v l = 0 := by simp [cartanPart, hl]

@[simp] theorem corootCoords_apply_root {l : ι} (hl : l ∈ C.roots) :
    R.corootCoords (A := A) l = 0 := by simp [corootCoords, R.coroot_cartan l hl]

@[simp] theorem wallPart_apply_root (v : ι → A) {l : ι} (hl : l ∈ C.roots) :
    R.wallPart v l = 0 := by simp [wallPart, hl]

theorem weightValue_corootCoords : C.weightValue i (R.corootCoords : ι → A) = 2 := by
  have h := map_linearForm (algebraMap k A) (RingHom.id k) (C.weight i) (C.basis.repr R.coroot)
  simpa only [Data.weightValue, corootCoords, RingHom.comp_id, R.weight_coroot, map_ofNat] using h.symm

theorem weightValue_wallPart [CharZero k] (v : ι → A) : C.weightValue i (R.wallPart v) = 0 := by
  rw [wallPart, map_sub, map_smul, R.weightValue_corootCoords, smul_eq_mul, parameter]
  have htwo : algebraMap k A (2 : k)⁻¹ * (2 : A) = 1 := by
    rw [← map_ofNat (algebraMap k A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  rw [mul_right_comm, htwo, one_mul, sub_self]

include R in
theorem weightValue_opposite (v : ι → A) : C.weightValue j v = -C.weightValue i v := by
  simp [Data.weightValue, R.weight_neg, linearForm_apply, Finset.sum_neg_distrib]

theorem vector_corootCoords : C.vector (R.corootCoords : ι → A) = 1 ⊗ₜ[k] R.coroot := by
  apply (C.basis.baseChange A).equivFun.injective
  funext l
  change ((C.basis.baseChange A).repr (C.vector R.corootCoords) : ι → A) l =
    (C.basis.baseChange A).repr (1 ⊗ₜ[k] R.coroot) l
  rw [C.repr_vector, Module.Basis.baseChange_repr_tmul]
  simp [corootCoords, Algebra.smul_def]

theorem vector_single (l : ι) (a : A) : C.vector (Pi.single l a) = a ⊗ₜ[k] C.basis l := by
  apply (C.basis.baseChange A).equivFun.injective
  change ((C.basis.baseChange A).repr (C.vector (Pi.single l a)) : ι → A) =
    ((C.basis.baseChange A).repr (a ⊗ₜ[k] C.basis l) : ι → A)
  rw [C.repr_vector, C.repr_tmul_basis]

theorem vector_decomp (v : ι → A)
    (hv : ∀ l ∈ C.roots, l ≠ i → l ≠ j → v l = 0) :
    C.vector v = C.vector (R.wallPart v) + R.parameter v • (1 ⊗ₜ[k] R.coroot) +
      v i • (1 ⊗ₜ[k] C.basis i) + R.oppositeCoord v • (algebraMap k A R.scale ⊗ₜ[k] C.basis j) := by
  have h : v = R.cartanPart v + Pi.single i (v i) + Pi.single j (v j) := by
    funext l
    by_cases hli : l = i
    · subst l
      simp [Pi.single_eq_of_ne R.ne, R.left_mem]
    by_cases hlj : l = j
    · subst l
      simp [Pi.single_eq_of_ne R.ne.symm, R.right_mem]
    by_cases hl : l ∈ C.roots
    · simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj, hl, hv l hl hli hlj]
    · simp [cartanPart, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj, hl]
  have hc : R.cartanPart v = R.wallPart v + R.parameter v • R.corootCoords := by
    simp [wallPart]
  calc
    C.vector v = C.vector (R.cartanPart v) + v i ⊗ₜ[k] C.basis i + v j ⊗ₜ[k] C.basis j := by
      conv_lhs => rw [h]
      rw [map_add, map_add, vector_single, vector_single]
    _ = _ := by
      rw [hc, map_add, map_smul, R.vector_corootCoords]
      simp only [← TensorProduct.tmul_eq_smul_one_tmul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, oppositeCoord, mul_right_comm, ← map_mul,
        Units.inv_mul, map_one, one_mul]

section Map

variable {B : Type*} [CommRing B] [Algebra k B] (g : A →+* B)
    (hg : g.comp (algebraMap k A) = algebraMap k B)

omit [Algebra k A] [Algebra k B] in
theorem map_cartanPart (v : ι → A) : g ∘ R.cartanPart v = R.cartanPart (g ∘ v) := by
  funext l
  by_cases hl : l ∈ C.roots <;> simp [cartanPart, hl]

include hg

theorem map_corootCoords : g ∘ (R.corootCoords : ι → A) = R.corootCoords := by
  exact congrArg (fun (f : k →+* B) => f ∘ C.basis.repr R.coroot) hg

theorem map_parameter (v : ι → A) : g (R.parameter v) = R.parameter (g ∘ v) := by
  simp only [parameter, Data.weightValue, map_mul, map_linearForm, hg, R.map_cartanPart g]
  exact congrArg (fun (f : k →+* B) => f (2 : k)⁻¹ * C.weightValue i (R.cartanPart (g ∘ v))) hg

theorem map_wallPart (v : ι → A) : g ∘ R.wallPart v = R.wallPart (g ∘ v) := by
  funext l
  have hl := congrFun (R.map_cartanPart g v) l
  have hc := congrFun (R.map_corootCoords g hg) l
  change g (R.cartanPart v l - R.parameter v * R.corootCoords l) =
    R.cartanPart (g ∘ v) l - R.parameter (g ∘ v) * R.corootCoords l
  rw [map_sub, map_mul, R.map_parameter g hg]
  exact congrArg₂ (fun a c => a - R.parameter (g ∘ v) * c) hl hc

theorem map_oppositeCoord (v : ι → A) : g (R.oppositeCoord v) = R.oppositeCoord (g ∘ v) := by
  rw [oppositeCoord, map_mul, oppositeCoord]
  exact congrArg (fun (f : k →+* B) => f (↑R.scale⁻¹ : k) * g (v j)) hg

end Map

end RootPair
end
end Langlands.Algebra.HarishChandra.LieRootChart
