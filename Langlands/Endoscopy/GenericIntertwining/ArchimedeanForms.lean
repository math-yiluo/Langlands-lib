import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentPairs
import Langlands.Representation.RealReductive.Instances.GeneralLinear
import Langlands.Group.Unitary.Basic

/-! # Real reductive realizations of isometry groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura
open scoped _root_.Matrix

universe u

/-- Two commuting involutions on the ambient algebra. The first defines the form
and the second defines the maximal compact. The Gram matrix is unitary for the second. -/
structure IsometryModel {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (U : Subgroup Aˣ) where
  form : AlgebraInvolution ℝ A
  dagger : AlgebraInvolution ℝ A
  positive : dagger.IsPositive
  commute : ∀ X, dagger (form X) = form (dagger X)
  gram : Aˣ
  normalized : dagger.units gram = gram⁻¹
  mem : ∀ g, g ∈ U ↔ form (g : A) * (gram : A) * (g : A) = (gram : A)

namespace IsometryModel

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  {U : Subgroup Aˣ} (M : IsometryModel U)

/-- Real scalar equations cutting out the full isometry group on units. -/
def equations : Set (A → ℝ) :=
  Set.range fun ℓ : Module.Dual ℝ A => fun X => ℓ (M.form X * (M.gram : A) * X - M.gram)

private def bilin (ℓ : Module.Dual ℝ A) : A →ₗ[ℝ] A →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => ℓ (M.form X * (M.gram : A) * Y))
    (by intros; simp only [add_mul, map_add])
    (by intros; simp only [smul_mul_assoc, map_smul, smul_eq_mul])
    (by intros; simp only [mul_add, map_add])
    (by intros; simp only [mul_smul_comm, map_smul, smul_eq_mul])

theorem equations_polynomial : M.equations ⊆ polynomialFunctions A := by
  rintro _ ⟨ℓ, rfl⟩
  change (fun X => ℓ (M.form X * (M.gram : A) * X - M.gram)) ∈ polynomialFunctions A
  have h : (fun X => ℓ (M.form X * (M.gram : A) * X - M.gram)) =
      (fun X => M.bilin ℓ X X) + fun _ => -ℓ M.gram := by
    funext X
    simp [bilin, sub_eq_add_neg]
  rw [h]
  exact Subalgebra.add_mem _ (bilin_diag_mem_polynomialFunctions _) (const_mem_polynomialFunctions _)

theorem mem_equations (g : Aˣ) : g ∈ U ↔ ∀ p ∈ M.equations, p g = 0 := by
  rw [M.mem, equations, Set.forall_mem_range, ← sub_eq_zero]
  exact (Module.forall_dual_apply_eq_zero_iff ℝ _).symm

theorem mem_units (g : Aˣ) : g ∈ U ↔ M.form.units g * M.gram * g = M.gram := by
  rw [M.mem, Units.ext_iff]
  rfl

theorem dagger_mem {g : Aˣ} (hg : g ∈ U) : M.dagger.units g ∈ U := by
  have h := congrArg M.dagger.units ((M.mem_units g).mp hg)
  have hc : M.dagger.units (M.form.units g) = M.form.units (M.dagger.units g) :=
    Units.ext (M.commute g)
  rw [AlgebraInvolution.units_mul, AlgebraInvolution.units_mul, hc, M.normalized] at h
  rw [M.mem_units]
  have he : M.form.units (M.dagger.units g) =
      M.gram * (M.dagger.units g)⁻¹ * M.gram⁻¹ := by
    calc
      _ = M.gram * (M.dagger.units g)⁻¹ *
          (M.dagger.units g * (M.gram⁻¹ * M.form.units (M.dagger.units g))) := by group
      _ = _ := by rw [h]
  rw [he]
  group

variable [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology ℝ A]

/-- Realization of an open subgroup using the equations of the full isometry group. -/
def realize (T : Subgroup Aˣ) (hle : T ≤ U) (ho : IsOpen {g : U | (g : Aˣ) ∈ T})
    (hd : ∀ g ∈ T, M.dagger.units g ∈ T) : RealReductiveGroup A T where
  dagger := M.dagger
  dagger_isPositive := M.positive
  toUnits := T.subtype
  isEmbedding := Topology.IsEmbedding.subtypeVal
  equations := M.equations
  equations_le := M.equations_polynomial
  hull := U
  mem_hull := M.mem_equations
  dagger_mem_hull _ hg := M.dagger_mem hg
  range_le := by rw [Subgroup.range_subtype]; exact hle
  isOpen_range := by rw [Subgroup.range_subtype]; exact ho
  dagger_mem_range g := ⟨⟨_, hd _ g.property⟩, rfl⟩

/-- The full group, with its subgroup topology from the units. -/
def full : RealReductiveGroup A U :=
  M.realize U le_rfl (by simpa only [show {g : U | (g : Aˣ) ∈ U} = Set.univ from
    Set.eq_univ_of_forall fun g => g.property] using (isOpen_univ : IsOpen (Set.univ : Set U)))
    (fun _ h => M.dagger_mem h)

/-- Inclusion of the open subgroup with its inherited realization. -/
def inclusion (T : Subgroup Aˣ) (hle : T ≤ U) (ho : IsOpen {g : U | (g : Aˣ) ∈ T})
    (hd : ∀ g ∈ T, M.dagger.units g ∈ T) :
    SmoothModel.OpenRealization (M.realize T hle ho hd) M.full where
  inc := Subgroup.inclusion hle
  embedding := by
    constructor
    · apply (Topology.IsEmbedding.of_comp_iff (Topology.IsEmbedding.subtypeVal (p := (· ∈ U)))).mp
      exact Topology.IsEmbedding.subtypeVal
    · have e : Set.range (Subgroup.inclusion hle) = {g : U | (g : Aˣ) ∈ T} := by
        ext g
        exact ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨g, h⟩, rfl⟩⟩
      rw [e]
      exact ho
  units _ := rfl
  dagger := rfl

end IsometryModel

namespace ClassicalForm

variable {n : ℕ} {K : Type*} [RCLike K]

/-- Transpose over the coefficient field, as an involution over the reals. -/
def transpose : AlgebraInvolution ℝ (Matrix (Fin n) (Fin n) K) where
  linear := { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
              map_smul' := fun r X => Matrix.transpose_smul r X }
  map_one := Matrix.transpose_one
  map_mul := Matrix.transpose_mul
  involutive := Matrix.transpose_transpose

/-- The group of a bilinear form without a determinant cut. -/
abbrev isometries (J : GeneralLinear n K) := UnitaryGroup.ofForm (AlgHom.id K K) J.val

/-- The determinant-one subgroup. -/
abbrev special (J : GeneralLinear n K) := isometries J ⊓ GeneralLinear.determinant.ker

variable (J : GeneralLinear n K)

theorem mem_isometries (g : GeneralLinear n K) :
    g ∈ isometries J ↔ g.valᵀ * J.val * g.val = J.val := Iff.rfl

/-- A bilinear isometry model, also for complex bilinear forms. -/
def bilinear (hp : (AlgebraInvolution.ofStar :
    AlgebraInvolution ℝ (Matrix (Fin n) (Fin n) K)).IsPositive)
    (hJ : J.valᴴ * J.val = 1) : IsometryModel (isometries J) where
  form := transpose
  dagger := AlgebraInvolution.ofStar
  positive := hp
  commute _ := rfl
  gram := J
  normalized := Units.ext (J.inv_eq_of_mul_eq_one_left hJ).symm
  mem := mem_isometries J

theorem det_cases {g : GeneralLinear n K} (hg : g ∈ isometries J) :
    g.val.det = 1 ∨ g.val.det = -1 := by
  have h := congrArg Matrix.det ((mem_isometries J g).mp hg)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have hj : J.val.det ≠ 0 := (GeneralLinear.determinant J).ne_zero
  apply mul_self_eq_one_iff.mp
  apply mul_right_cancel₀ hj
  rw [one_mul, mul_right_comm, h]

theorem special_open : IsOpen {g : isometries J | (g : GeneralLinear n K) ∈ special J} := by
  have he : {g : isometries J | (g : GeneralLinear n K) ∈ special J} =
      {g : isometries J | g.val.val.det ≠ -1} := by
    ext g
    change (_ ∧ GeneralLinear.determinant (g : GeneralLinear n K) = 1) ↔ _
    rw [Units.ext_iff]
    change (_ ∧ g.val.val.det = 1) ↔ g.val.val.det ≠ -1
    constructor
    · rintro ⟨_,h⟩
      rw [h]
      norm_num
    · exact fun h => ⟨g.property, (det_cases J g.property).resolve_right h⟩
  rw [he]
  exact isOpen_ne_fun (Units.continuous_val.comp continuous_subtype_val).matrix_det continuous_const

theorem special_dagger (M : IsometryModel (isometries J))
    (hd : M.dagger = AlgebraInvolution.ofStar) (g : GeneralLinear n K) (hg : g ∈ special J) :
    M.dagger.units g ∈ special J := by
  refine ⟨M.dagger_mem hg.1, ?_⟩
  have h : g.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hg.2)
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  rw [hd]
  change (g.valᴴ).det = 1
  rw [Matrix.det_conjTranspose, h, star_one]

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]

/-- The real reductive determinant-one group in the same algebra. -/
def specialGroup (M : IsometryModel (isometries J)) (hd : M.dagger = AlgebraInvolution.ofStar) :=
  M.realize (special J) inf_le_left (special_open J) (special_dagger J M hd)

/-- The determinant-one inclusion, including the comparison of the two realizations. -/
def specialInclusion (M : IsometryModel (isometries J)) (hd : M.dagger = AlgebraInvolution.ofStar) :
    SmoothModel.OpenRealization (specialGroup J M hd) M.full :=
  M.inclusion (special J) inf_le_left (special_open J) (special_dagger J M hd)

end ClassicalForm
end Langlands.Endoscopy.GenericIntertwining
