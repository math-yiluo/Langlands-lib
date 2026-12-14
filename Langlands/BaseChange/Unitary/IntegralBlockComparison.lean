import Langlands.BaseChange.Unitary.IntegralBlockOrbitLevel
import Langlands.BaseChange.Unitary.BlockRationalModel
import Langlands.GroupScheme.BaseChangeBasePointsTopology
import Langlands.Group.GL.LocalFieldTopology

/-! # Rational Borel models from point comparisons on a family of integral orbits -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct
universe u

namespace Langlands.BaseChange.Unitary.IntegralBlockProduct

open GroupScheme PrincipalSeries

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {n : ℕ} {I : Type u} [Finite I] (D : I → IntegralBlockOrbit ↥𝒪[k] n)

set_option quotPrecheck false in
local notation "A" => ↥𝒪[k]
set_option quotPrecheck false in
local notation "V" => Over.mk (Spec.algebraMap ↥𝒪[k] k)

local instance pointTopology : TopologicalSpace (V ⟶ (ambient D).X) :=
  (ambient D).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of A) k)

/-- A point of the product expressed in matrix coordinates on one orbit. -/
abbrev coordinates (x : V ⟶ (ambient D).X) (i : I) :=
  (D i).matrixEquiv k (points D V x i)

/-- Entrywise comparisons sufficient to realize the given Borel data by the product. -/
structure Comparison (B : BorelData G) where
  equiv : (V ⟶ (ambient D).X) ≃* G
  continuous : Continuous equiv
  level (x : V ⟶ (ambient D).X) : equiv x ∈ B.level.subgroup ↔ ∀ i,
    (∀ w a b, ∃ t : (D i).E w, (1 : (D i).R ⊗[A] k) ⊗ₜ[(D i).R] t =
      (coordinates D x i).val.1.val.val w a b) ∧
    ∃ r : (D i).Rˣ, algebraMap (D i).R ((D i).R ⊗[A] k) r.val = (coordinates D x i).val.2.val
  torus (x : V ⟶ (ambient D).X) : equiv x ∈ B.borel.M ↔
    ∀ i w a b, a ≠ b → (coordinates D x i).val.1.val.val w a b = 0
  borel (x : V ⟶ (ambient D).X) : equiv x ∈ B.borel.P ↔
    ∀ i w a b, b < a → (coordinates D x i).val.1.val.val w a b = 0
  radical (x : V ⟶ (ambient D).X) : equiv x ∈ B.borel.U ↔ ∀ i,
    (∀ w a b, b < a → (coordinates D x i).val.1.val.val w a b = 0) ∧
    (coordinates D x i).val.2 = 1 ∧ ∀ w a, (coordinates D x i).val.1.val.val w a a = 1

namespace Comparison

variable {D} [ContinuousMul G] [T2Space G] [BaireSpace G] {B : BorelData G}
  (C : Comparison D B)

/-- The product carries the prescribed local Borel data, with its given topology and level. -/
def modelPoints : BlockModelPoints k B where
  ambient := ambient D
  upper := triangular D
  diag := diag D
  i := incl D
  p := embed D
  δ := proj D
  cover := cover D
  equiv := C.equiv
  topology := by
    have := (cover D).pair.1.smooth
    let _ := LocalFieldTopology.secondCountableTopology k
    let _ := LocalFieldTopology.t2Space k
    let _ := (cover D).pair.1.isAffineHom
    let _ : IsAffine (ambient D).X.left := isAffine_of_isAffineHom (ambient D).X.hom
    exact isHomeomorph_baseChangeBasePoints_trans A k (ambient D) C.equiv C.continuous
  level x := by
    have hi : Function.Injective (algebraMap A k) := IsFractionRing.injective A k
    exact (C.level x).trans ((extends_iff D x).trans
      (forall_congr' fun i => (D i).extends_entries k hi _)).symm
  torus x := (C.torus x).trans ((diagonal_iff D x).trans
    (forall_congr' fun i => (D i).diagonal_entries k _)).symm
  borel x := (C.borel x).trans ((triangular_iff D x).trans
    (forall_congr' fun i => (D i).triangular_entries k _)).symm
  radical x := (C.radical x).trans ((unitriangular_iff D x).trans
    (forall_congr' fun i => (D i).unitriangular_entries k _)).symm

include C in
theorem exists_model [Nonempty I] : ∃ M : RationalBorelModel k B, M.HasInducedCenter :=
  ⟨C.modelPoints.rationalBorelModel, induced_center D k⟩

end Comparison
end Langlands.BaseChange.Unitary.IntegralBlockProduct
