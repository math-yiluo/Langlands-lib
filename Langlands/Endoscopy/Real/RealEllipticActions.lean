import Langlands.Endoscopy.Real.RealEllipticSymmetry

/-! # Real and diagram actions on the spin model -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal hiding matrix
open Langlands.QuadraticForm EllipticFiltration EllipticKilling EllipticTriple
open _root_.Matrix

variable {m : ℕ}

namespace Symmetry

variable (s : Symmetry m)

def onMatrix (M : Mat m) : Mat m := (s.scalar.mapMatrix M).submatrix s.perm s.perm

theorem onMatrix_entry (M : Mat m) (i j : Index m) :
    s.onMatrix M i j = s.scalar (M (s.perm i) (s.perm j)) := rfl

theorem onMatrix_det (M : Mat m) : (s.onMatrix M).det = s.scalar M.det := by
  rw [onMatrix, det_submatrix_equiv_self, RingHom.map_det]

theorem onMatrix_mulVec (M : Mat m) (x : Space m ℂ) :
    s.onMatrix M *ᵥ s.onSpace x = s.onSpace (M *ᵥ x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, onMatrix_entry, onSpace, map_sum]
  exact Fintype.sum_equiv s.perm _ _ fun j => (map_mul s.scalar _ _).symm

theorem intertwine (g : Spin m) (x : Space m ℂ) :
    s.onCl (CliffordSpinLift.unit (quad m) g) * CliffordAlgebra.ι (quad m) x =
    CliffordAlgebra.ι (quad m) (s.onMatrix (vector m g) *ᵥ x) *
      s.onCl (CliffordSpinLift.unit (quad m) g) := by
  have h := congrArg s.onCl (CliffordSpinLift.unit_mul_vector (quad m) g (s.onSpace x))
  rw [map_mul, map_mul, onCl_vector, onCl_vector, ← vector_apply, ← onMatrix_mulVec,
    onSpace_inv] at h
  exact h

/-- Transport the Clifford unit and the vector matrix together. -/
def transform (g : Spin m) : Spin m :=
  let u := Units.map s.onCl.toMonoidHom (CliffordSpinLift.unit (quad m) g)
  let M := s.onMatrix (vector m g)
  have hd : M.det = 1 := by rw [onMatrix_det, special, map_one]
  let f := M.toLinearEquiv' (Matrix.invertibleOfIsUnitDet _ (by rw [hd]; exact isUnit_one))
  ⟨(u, f), by
    refine ⟨?_, ?_, ?_, s.intertwine g⟩
    · change CliffordAlgebra.involute (s.onCl (CliffordSpinLift.unit (quad m) g)) =
        s.onCl (CliffordSpinLift.unit (quad m) g)
      rw [onCl_involute, CliffordSpinLift.involute_unit]
    · change CliffordAlgebra.reverse (s.onCl (CliffordSpinLift.unit (quad m) g)) *
        s.onCl (CliffordSpinLift.unit (quad m) g) = 1
      rw [onCl_reverse, ← map_mul, CliffordSpinLift.reverse_mul_unit, map_one]
    · apply Units.ext
      change (LinearEquiv.det f : ℂ) = 1
      rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
      change (LinearMap.toMatrix' (Matrix.toLin' M)).det = 1
      rw [LinearMap.toMatrix'_toLin', hd]⟩

theorem unit_transform (g : Spin m) : (CliffordSpinLift.unit (quad m) (s.transform g) : Cl m) =
    s.onCl (CliffordSpinLift.unit (quad m) g) := rfl

theorem transform_inv (g : Spin m) : s.transform (s.transform g) = g := by
  apply unit_injective
  apply Units.ext
  rw [unit_transform, unit_transform, onCl_inv]

/-- The resulting involutive automorphism of the spin group. -/
def onSpin : MulAut (Spin m) where
  toFun := s.transform
  invFun := s.transform
  left_inv := s.transform_inv
  right_inv := s.transform_inv
  map_mul' g h := by
    apply unit_injective
    apply Units.ext
    rw [map_mul, Units.val_mul, unit_transform, unit_transform, unit_transform,
      map_mul, Units.val_mul, map_mul]

theorem unit_onSpin (g : Spin m) : (CliffordSpinLift.unit (quad m) (s.onSpin g) : Cl m) =
    s.onCl (CliffordSpinLift.unit (quad m) g) := rfl

theorem vector_onSpin (g : Spin m) : vector m (s.onSpin g) = s.onMatrix (vector m g) :=
  LinearMap.toMatrix'_toLin' _

theorem onSpin_inv (g : Spin m) : s.onSpin (s.onSpin g) = g := s.transform_inv g

theorem onSpin_commute (t : Symmetry m) (hz : Function.Commute s.scalar t.scalar)
    (hp : Function.Commute s.perm t.perm) : Function.Commute s.onSpin t.onSpin := by
  intro g
  apply unit_injective
  apply Units.ext
  simp only [unit_onSpin]
  exact s.onCl_commute t hz hp _

theorem onSpin_shear {i j : Index m} (h : i ≠ j) (z : ℂ) :
    s.onSpin (shear h z) = shear (s.perm.injective.ne h) (s.scalar z) := by
  apply unit_injective
  apply Units.ext
  rw [unit_onSpin, unit_shear, unit_shear, map_add, map_one, onCl_smul, onCl_blade]

theorem onSpin_radical {d : Index m → ℤ} (hd : ∀ i, d (s.perm i) = d i)
    (g : Spin m) (hg : g ∈ radical d) : s.onSpin g ∈ radical d := by
  refine radical_induction (P := fun a => s.onSpin a ∈ radical d) ?_ ?_ hg
  · rw [map_one]; exact (radical d).one_mem
  intro i j h hij z a ha
  rw [map_mul, onSpin_shear]
  exact (radical d).mul_mem (shear_mem _ (by rw [hd,hd]; exact hij) _) ha

/-- Apply the same scalar and axis operations to a skew endomorphism. -/
def onLie (X : algebra m) : algebra m :=
  ofMatrix (s.onMatrix (matrix X)) (by
    intro i j
    rw [onMatrix_entry, onMatrix_entry, s.swap, s.swap, skew_entry X (s.perm i), map_neg])

theorem matrix_onLie (X : algebra m) : matrix (s.onLie X) = s.onMatrix (matrix X) :=
  matrix_ofMatrix _ _

theorem onLie_inv (X : algebra m) : s.onLie (s.onLie X) = X := by
  apply matrix_injective
  ext i j
  rw [matrix_onLie, matrix_onLie, onMatrix_entry, onMatrix_entry, s.perm_inv i,
    s.perm_inv j, s.scalar_inv _]

end Symmetry

/-- The pinned diagram symmetry exchanges the last pair. -/
def diagramSymmetry (m : ℕ) : Symmetry m where
  scalar := RingHom.id ℂ
  perm := EllipticKernel.flip m
  scalar_inv _ := rfl
  perm_inv i := by simp [EllipticKernel.flip]
  swap i := by
    rcases i with (_ | i) | (_ | i) <;> simp [EllipticKernel.flip, Equiv.swap_apply_def]
  degree i := by
    rcases i with (_ | i) | (_ | i) <;>
      simp [EllipticKernel.flip, Equiv.swap_apply_def, EllipticFiltration.grade, EllipticWord.level]

/-- Complex conjugation for the quasi-split form, including the parity-dependent swap. -/
def realSymmetry (m : ℕ) : Symmetry m where
  scalar := starRingEnd ℂ
  perm := EllipticToral.realIndex m
  scalar_inv z := star_star z
  perm_inv i := by
    unfold EllipticToral.realIndex
    split
    · exact (diagramSymmetry m).perm_inv i
    · rfl
  swap i := by
    unfold EllipticToral.realIndex
    split
    · exact (diagramSymmetry m).swap i
    · rfl
  degree i := by
    unfold EllipticToral.realIndex
    split
    · exact (diagramSymmetry m).degree i
    · rfl

theorem actions (m : ℕ) : EllipticVector.Actions (vector m) matrix
    (radical EllipticFiltration.grade) (radical (-EllipticFiltration.grade))
    (realSymmetry m).onSpin (diagramSymmetry m).onSpin
    (realSymmetry m).onLie (diagramSymmetry m).onLie where
  real g i j := by rw [Symmetry.vector_onSpin]; rfl
  diagram g i j := by rw [Symmetry.vector_onSpin]; rfl
  realLie x i j := by rw [Symmetry.matrix_onLie]; rfl
  diagramLie x i j := by rw [Symmetry.matrix_onLie]; rfl
  realU := (realSymmetry m).onSpin_radical (realSymmetry m).degree
  realV := (realSymmetry m).onSpin_radical (fun i => congrArg Neg.neg ((realSymmetry m).degree i))
  diagramU := (diagramSymmetry m).onSpin_radical (diagramSymmetry m).degree
  diagramV := (diagramSymmetry m).onSpin_radical (fun i => congrArg Neg.neg ((diagramSymmetry m).degree i))
  commute := by
    apply Symmetry.onSpin_commute (diagramSymmetry m) (realSymmetry m) (fun _ => rfl)
    intro i
    change EllipticKernel.flip m (EllipticToral.realIndex m i) =
      EllipticToral.realIndex m (EllipticKernel.flip m i)
    unfold EllipticToral.realIndex
    split <;> rfl

end Langlands.Endoscopy.Real.EllipticClifford
