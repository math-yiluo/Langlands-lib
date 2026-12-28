import Langlands.Endoscopy.LieKernel.SplitMatrixCoordinates
import Langlands.Group.GL.AlgebraicPointTopology
import Langlands.GroupScheme.GeneralLinearPointTopology
import Langlands.Group.GL.IntegralSubgroup
import Langlands.BaseChange.TwistedVanDijk.Groups

/-! # Topology of the rational points of `GL₂` and the Iwasawa decomposition -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

universe u

variable {F : Type u} [Field F]

/-- The matrix of a rational point is its matrix in the identity test. -/
theorem mat_eq (g : rationalPoints (G2 F)) :
    mat g = GeneralLinear.rationalPointsEquiv 2 (CommRingCat.of F) g := by
  apply Units.ext
  ext i j
  rw [GeneralLinear.rationalPointsEquiv_apply_apply]
  change GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) (CommAlgCat.of (CommRingCat.of F) F)
    (AffineWeil.sectionsCoeffEquiv F (G2 F) g) i j = _
  rw [GeneralLinear.affinePointsEquiv_entry_evaluation]
  change (Scheme.ΓSpecIso (CommRingCat.of F)).hom
    ((AffineWeil.sectionsCoeffEquiv F (G2 F) g).left.appTop _) = _
  rw [AffineWeil.sectionsCoeffEquiv_left]
  rfl

/-- The upper unipotent matrix with entry `u`. -/
def unip (u : F) : GL (Fin 2) F where
  val := !![1, u; 0, 1]
  inv := !![1, -u; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem unip_val (u : F) : (unip u : Matrix (Fin 2) (Fin 2) F) = !![1, u; 0, 1] := rfl

theorem unip_add (u v : F) : unip (u + v) = unip u * unip v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unip, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The upper unipotent matrices as a homomorphism. -/
def unipHom : Multiplicative F →* GL (Fin 2) F where
  toFun u := unip u.toAdd
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [unip]
  map_mul' u v := unip_add u.toAdd v.toAdd

/-- The upper unipotent rational points. -/
def nSub : Subgroup (rationalPoints (G2 F)) := (unipHom.range).comap mat.toMonoidHom

theorem mem_nSub_iff (g : rationalPoints (G2 F)) :
    g ∈ nSub ↔ ∃ u : F, mat g = unip u := by
  change mat g ∈ unipHom.range ↔ _
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u.toAdd, hu.symm⟩
  · rintro ⟨u, hu⟩; exact ⟨Multiplicative.ofAdd u, hu.symm⟩

/-- The diagonal rational points. -/
def tSub : Subgroup (rationalPoints (G2 F)) :=
  torus (G2 F) (coord (F := F) (Matrix.diagonal ![0, 1]))

theorem mem_tSub_iff (g : rationalPoints (G2 F)) :
    g ∈ tSub ↔ (mat g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧
      (mat g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
  mem_torus_diag_iff zero_ne_one g

theorem torus_diag_eq {a b : F} (hab : a ≠ b) :
    torus (G2 F) (coord (F := F) (Matrix.diagonal ![a, b])) = tSub := by
  ext g; rw [mem_torus_diag_iff hab, mem_tSub_iff]

theorem mem_nSub_iff' (g : rationalPoints (G2 F)) :
    g ∈ nSub ↔ (mat g : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 ∧
      (mat g : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 ∧ (mat g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
  rw [mem_nSub_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [hu]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h00, h11, h10⟩
    refine ⟨(mat g : Matrix (Fin 2) (Fin 2) F) 0 1, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, h10]

section Valued

variable [ValuativeRel F]

/-- The integral points `GL₂(𝒪)` as rational points. -/
def kSub : Subgroup (rationalPoints (G2 F)) :=
  (BaseChange.TwistedVanDijk.integralGL F 2).comap mat.toMonoidHom

theorem mem_kSub_iff (g : rationalPoints (G2 F)) :
    g ∈ kSub ↔ mat g ∈ BaseChange.TwistedVanDijk.integralGL F 2 := Iff.rfl

/-- Iwasawa decomposition of a matrix: diagonal times unipotent times integral. -/
theorem exists_iwasawa (g : GL (Fin 2) F) :
    ∃ t : GL (Fin 2) F, (t : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧
      (t : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧ ∃ u : F,
      ∃ k ∈ BaseChange.TwistedVanDijk.integralGL F 2, g = t * unip u * k := by
  obtain ⟨b, hb, k, hk, rfl⟩ := GeneralLinear.Iwasawa.exists_upperTriangular_mul
    (ValuativeRel.valuation F) (n := 1) g
  have hb10 : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := hb (by decide)
  have hdet : (b : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit b) |>.ne_zero
  rw [Matrix.det_fin_two, hb10, mul_zero, sub_zero] at hdet
  have h0 : (b : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := left_ne_zero_of_mul hdet
  have h1 : (b : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  let t : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(b : Matrix (Fin 2) (Fin 2) F) 0 0, 0; 0, (b : Matrix (Fin 2) (Fin 2) F) 1 1]
    (by simp [Matrix.det_fin_two, h0, h1])
  refine ⟨t, rfl, rfl, (b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 0 0,
    k, ?_, ?_⟩
  · have := (Conductor.mem_integralSubgroup _ 1 k).mp hk
    exact (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr this
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [t, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, hb10,
        h0, mul_div_cancel₀]

end Valued

section Top

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open scoped LieKernel.Instances

/-- The matrix of a rational point, as a topological group isomorphism. -/
def matHomeo : rationalPoints (G2 F) ≃ₜ* GL (Fin 2) F :=
  GeneralLinear.rationalPointsContinuousMulEquiv 2 F

theorem matHomeo_apply (g : rationalPoints (G2 F)) : matHomeo g = mat g := (mat_eq g).symm

theorem continuous_mat : Continuous (fun g : rationalPoints (G2 F) => mat g) := by
  have h : (fun g : rationalPoints (G2 F) => mat g) = fun g => matHomeo g :=
    funext fun g => (matHomeo_apply g).symm
  rw [h]
  exact matHomeo.continuous

theorem continuous_mat_entry (i j : Fin 2) :
    Continuous (fun g : rationalPoints (G2 F) => (mat g : Matrix (Fin 2) (Fin 2) F) i j) :=
  (continuous_apply j).comp (Matrix.GeneralLinearGroup.continuous_apply _ continuous_mat i)

theorem isClosed_tSub : IsClosed (tSub (F := F) : Set (rationalPoints (G2 F))) := by
  have : (tSub (F := F) : Set (rationalPoints (G2 F))) =
      {g | (mat g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0} ∩
        {g | (mat g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0} := by
    ext g; exact mem_tSub_iff g
  rw [this]
  exact (isClosed_eq (continuous_mat_entry 0 1) continuous_const).inter
    (isClosed_eq (continuous_mat_entry 1 0) continuous_const)

theorem isClosed_nSub : IsClosed (nSub (F := F) : Set (rationalPoints (G2 F))) := by
  have : (nSub (F := F) : Set (rationalPoints (G2 F))) =
      {g | (mat g : Matrix (Fin 2) (Fin 2) F) 0 0 = 1} ∩
        ({g | (mat g : Matrix (Fin 2) (Fin 2) F) 1 1 = 1} ∩
          {g | (mat g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}) := by
    ext g; exact mem_nSub_iff' g
  rw [this]
  exact (isClosed_eq (continuous_mat_entry 0 0) continuous_const).inter
    ((isClosed_eq (continuous_mat_entry 1 1) continuous_const).inter
      (isClosed_eq (continuous_mat_entry 1 0) continuous_const))

theorem kSub_eq_preimage :
    (kSub (F := F) : Set (rationalPoints (G2 F))) =
      matHomeo ⁻¹' (BaseChange.TwistedVanDijk.integralGL F 2 : Set (GL (Fin 2) F)) := by
  ext g
  show mat g ∈ BaseChange.TwistedVanDijk.integralGL F 2 ↔
    matHomeo g ∈ BaseChange.TwistedVanDijk.integralGL F 2
  rw [matHomeo_apply]

theorem isOpen_kSub : IsOpen (kSub (F := F) : Set (rationalPoints (G2 F))) := by
  rw [kSub_eq_preimage]
  exact (BaseChange.TwistedVanDijk.isOpen_integralGL 2).preimage matHomeo.continuous

theorem isCompact_kSub : IsCompact (kSub (F := F) : Set (rationalPoints (G2 F))) := by
  rw [kSub_eq_preimage]
  exact (matHomeo.toHomeomorph.isCompact_preimage).mpr
    (BaseChange.TwistedVanDijk.isCompact_integralGL 2)

/-- `GL₂(𝒪)` as an open subgroup of the rational points. -/
def kOpen : OpenSubgroup (rationalPoints (G2 F)) := ⟨kSub, isOpen_kSub⟩

end Top

end Langlands.Endoscopy.LieKernel.SplitMatrix
