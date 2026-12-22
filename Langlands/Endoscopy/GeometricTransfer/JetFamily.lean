import Langlands.Endoscopy.GeometricTransfer.JetEquations
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Families of continuous forms on local orbital quotients -/

noncomputable section
open Module Topology
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.JetModel

universe u v w t
variable {ι : Type t} {X : ι → Type u} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
  (P : ∀ i, JetModel.{u,v,w} (X i))

/-- Reindex the coefficient arrays by the disjoint union of the index sets. -/
def flatten : (∀ i, (P i).Index → ℂ) ≃ₜ ((Σ i, (P i).Index) → ℂ) where
  toFun f j := f j.1 j.2
  invFun f i j := f ⟨i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun j => (continuous_apply j.2).comp (continuous_apply j.1)
  continuous_invFun := continuous_pi fun i => continuous_pi fun j =>
    continuous_apply (Sigma.mk (β := fun i => (P i).Index) i j)

/-- Product model for a tuple of tests, localized separately at each datum. -/
def product : JetModel (∀ i, X i) where
  Space := ∀ i, (P i).Space
  loc := LinearMap.pi fun i => (P i).loc.comp (LinearMap.proj i)
  onto y := by
    choose x hx using fun i => (P i).onto (y i)
    exact ⟨x, funext hx⟩
  Index := Σ i, (P i).Index
  coeff := ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj j.2 : ((P j.1).Index → ℂ) →L[ℂ] ℂ).comp
      ((P j.1).coeff.comp (ContinuousLinearMap.proj j.1 : (∀ i, (P i).Space) →L[ℂ] (P j.1).Space))
  closed := (flatten P).isClosedEmbedding.comp (IsClosedEmbedding.piMap fun i => (P i).closed)

abbrev Family := ∀ i, (P i).Space →L[ℂ] ℂ
variable [Fintype ι]

/-- The continuous functional represented by a finite tuple of local forms. -/
def assemble : Family P →ₗ[ℂ] ((∀ i, (P i).Space) →L[ℂ] ℂ) where
  toFun d := ∑ i, (d i).comp (ContinuousLinearMap.proj i)
  map_add' d e := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [sum_apply, add_apply,
      ContinuousLinearMap.comp_apply, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a d := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

theorem assemble_apply (d : Family P) (x : ∀ i, (P i).Space) :
    assemble P d x = ∑ i, d i (x i) := by
  change (∑ i, (d i).comp (ContinuousLinearMap.proj i : (∀ j, (P j).Space) →L[ℂ] _)) x = _
  rw [sum_apply]
  rfl

theorem assemble_single (d : Family P) (i : ι) (x : (P i).Space) :
    assemble P d (Pi.single i x) = d i x := by
  rw [assemble_apply, Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]
  · simp

theorem assemble_bijective : Function.Bijective (assemble P) := by
  constructor
  · intro d e he
    funext i
    apply ContinuousLinearMap.ext
    intro x
    rw [← assemble_single P d i x, ← assemble_single P e i x, he]
  · intro f
    refine ⟨fun i => f.comp (ContinuousLinearMap.single ℂ (fun j => (P j).Space) i), ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    rw [assemble_apply]
    exact ContinuousLinearMap.sum_comp_single ℂ (fun j => (P j).Space) f x

/-- The functional on global test tuples given by a family of supported forms. -/
def pack : Family P →ₗ[ℂ] Dual ℂ (∀ i, X i) := (product P).lift.comp (assemble P)

theorem pack_apply (d : Family P) (x : ∀ i, X i) :
    pack P d x = ∑ i, (P i).lift (d i) (x i) := assemble_apply P d ((product P).loc x)

theorem pack_injective : Function.Injective (pack P) :=
  (product P).lift_injective.comp (assemble_bijective P).1

theorem range_pack : LinearMap.range (pack P) = (product P).forms := by
  ext f
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨assemble P d, rfl⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨d, rfl⟩ := (assemble_bijective P).2 g
    exact ⟨d, rfl⟩

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (Q : JetModel Y)
  (T : Y →ₗ[ℂ] (∀ i, X i)) (L : Q.Space →L[ℂ] (product P).Space)
  (comm : ∀ x, (product P).loc (T x) = L (Q.loc x))

/-- Sum of the transposes on the local duals in fixed Haar coordinates. -/
def transferSum : Family P →ₗ[ℂ] (Q.Space →L[ℂ] ℂ) := (JetDual.pull L).comp (assemble P)

include comm in
theorem transferSum_lift (d : Family P) :
    Q.lift (transferSum P Q L d) = T.dualMap (pack P d) := by
  ext x
  change assemble P d (L (Q.loc x)) = assemble P d ((product P).loc (T x))
  rw [comm]

theorem transferSum_surjective (hinj : Function.Injective L) :
    Function.Surjective (transferSum P Q L) :=
  (JetDual.pull_surjective Q.realized L hinj).comp (assemble_bijective P).2

include comm in
theorem transferSum_kernel :
    (LinearMap.ker (transferSum P Q L)).map (pack P) = LinearMap.ker T.dualMap ⊓ (product P).forms := by
  rw [← range_pack]
  ext f
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨LinearMap.mem_ker.mpr ?_, d, rfl⟩
    rw [← transferSum_lift P Q T L comm, LinearMap.mem_ker.mp hd, map_zero]
  · rintro ⟨hf, d, rfl⟩
    refine ⟨d, LinearMap.mem_ker.mpr (Q.lift_injective ?_), rfl⟩
    rw [transferSum_lift P Q T L comm, LinearMap.mem_ker.mp hf, map_zero]

end Langlands.Endoscopy.GeometricTransfer.JetModel
