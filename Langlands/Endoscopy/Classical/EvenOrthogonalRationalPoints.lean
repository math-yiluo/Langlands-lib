import Langlands.Endoscopy.Classical.EvenOrthogonalScheme
import Langlands.Endoscopy.CoTempered.RationalRealization
import Langlands.GroupScheme.Rational.UnipotentCompactProP

/-! # Point topology of the connected even orthogonal matrix model -/

noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Matrix

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open GroupScheme Quaternionic
open Langlands.AlgebraicGeometry.PointTopology
universe u
variable {F : Type u} [Field F] [CharZero F] (m : ℕ) (d : Fˣ)
local instance : Nonempty (Coord m) := ⟨mid m⟩
local notation "R" => CommRingCat.of F
local notation "J" => gramUnit m d
local notation "N" => SplitBC.size SplitBC.Family.sp (m + 1)
local notation "A" => GroupScheme.GeneralLinear.groupScheme (Coord m) R
local notation "G" => scheme m d
local notation "test" => Over.mk (𝟙 (Spec R))
local notation "gl" => GroupScheme.GeneralLinear.rationalPointsEquiv N R
local notation "e₀" => GroupScheme.GeneralLinear.globalSectionsEquiv R
local notation "π" => GroupScheme.GeneralLinear.pointsEquiv (Coord m) R test
local notation "ρ" => ScalarNormOnePoints.matrix (rowForm m d)

theorem points_iff (g : GL (Coord m) F) :
    g ∈ points m d ↔ g.valᵀ * (J).val * g.val = (J).val ∧ g.val.det = 1 := by
  rw [mem_points_iff, SelfDualBlocks.twist_eq_self_iff, MonoidHom.mem_ker,
    Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]

theorem mem_range (x : test ⟶ (A).X) :
    x ∈ (SubgroupFunctor.range (embedding m d)).carrier test ↔ gl x ∈ points m d := by
  have h : x ∈ (SubgroupFunctor.range (embedding m d)).carrier test ↔ π x ∈ (ρ test).range := by
    rw [SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, (points_embedding m d test y).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, (π).injective ((points_embedding m d test y).trans hy)⟩
  rw [h, matrix_range, points_iff]
  let E : Matrix (Coord m) (Coord m) Γ((test).left, ⊤) ≃+* Matrix (Coord m) (Coord m) F :=
    (e₀).mapMatrix
  have hJ : E ((J).val.map (scalarMap test)) = (J).val := by
    ext i j
    change e₀ (scalarMap test ((J).val i j)) = (J).val i j
    simp [scalarMap, GroupScheme.GeneralLinear.globalSectionsEquiv]
    exact (e₀).apply_symm_apply _
  apply and_congr
  · rw [← E.injective.eq_iff, map_mul, map_mul, hJ]
    rfl
  · rw [← (e₀).injective.eq_iff, RingEquiv.map_det, map_one]
    rfl

instance affine_scheme : IsAffine (G).X.left := by
  let := (reductive m d).isAffineHom
  exact isAffine_of_isAffineHom (G).X.hom

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- The scheme point topology is the determinant-one matrix subgroup topology. -/
def equiv :
    letI := rationalPointTopology F (G).X
    RationalPoint F (G).X ≃ₜ* points m d := by
  letI : IsAffine (A).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
  letI := rationalPointTopology F (A).X
  letI := rationalPointTopology F (G).X
  exact (rationalPointSubgroupHomeomorph F (SubgroupFunctor.range (embedding m d))
    (embedding m d) ⟨(closed m d).mono_overHom, rfl⟩ (closed m d)).trans
      (Aubert.General.GroupTransport.subgroupEquiv
        (GroupScheme.GeneralLinear.rationalPointsMatrixHomeomorph (F := F) N)
        (mem_range m d))

theorem equiv_val (x : test ⟶ (G).X) :
    (equiv m d x).val = gl (x ≫ (embedding m d).hom.hom) := rfl

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
