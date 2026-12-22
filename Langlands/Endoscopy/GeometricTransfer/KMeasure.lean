import Langlands.Endoscopy.GeometricTransfer.KOrbital
import Langlands.Analysis.Local.HaarLine

/-! # Common Haar line in compatible component coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}

/-- The component Haar line in the coordinate of its orbital integration measure. -/
def Component.haar (c : Component α) : HaarFrame.{0} := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  exact { Line := HaarLine.Mes (rationalPoints G), coord := HaarLine.coord c.D.dg }

variable {K : MW.KSpace} (C : Data K)

/-- In a compatible family of chosen measures all component vectors have the
same coordinate. This is the diagonal for those choices. -/
def common : Submodule ℂ (∀ i, (C i).haar.Line) where
  carrier := {m | ∀ i j, (C i).haar.coord (m i) = (C j).haar.coord (m j)}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro m n hm hn i j
    simp only [Pi.add_apply, map_add, hm i j, hn i j]
  smul_mem' := by
    intro a m hm i j
    simp only [Pi.smul_apply, map_smul, hm i j]

abbrev Mes := ↥(common C)
abbrev DualMes := Module.Dual ℂ (Mes C)

/-- The common coordinate. Any component gives the same result. -/
def coord : Mes C ≃ₗ[ℂ] ℂ where
  toFun m := (C K.family.nonempty.some).haar.coord (m.val K.family.nonempty.some)
  invFun z := ⟨fun i => (C i).haar.coord.symm z, by intro i j; simp⟩
  left_inv m := by
    apply Subtype.ext
    funext i
    apply (C i).haar.coord.injective
    exact ((C i).haar.coord.apply_symm_apply _).trans (m.property _ i)
  right_inv _ := LinearEquiv.apply_symm_apply _ _
  map_add' _ _ := map_add (C K.family.nonempty.some).haar.coord _ _
  map_smul' _ _ := map_smul (C K.family.nonempty.some).haar.coord _ _

theorem coord_at (m : Mes C) (i : K.family.Index) :
    coord C m = (C i).haar.coord (m.val i) := m.property _ i

/-- Each component projection is an isomorphism of measure lines. -/
def atComponent (i : K.family.Index) : Mes C ≃ₗ[ℂ] (C i).haar.Line :=
  (coord C).trans (C i).haar.coord.symm

@[simp] theorem atComponent_apply (i : K.family.Index) (m : Mes C) :
    atComponent C i m = m.val i := by
  change (C i).haar.coord.symm (coord C m) = m.val i
  rw [coord_at C m i, LinearEquiv.symm_apply_apply]

/-- The vector of chosen measures and the corresponding coordinate on the dual. -/
def vector : Mes C := (coord C).symm 1

theorem expand (m : Mes C) : coord C m • vector C = m := by
  apply (coord C).injective
  simp [vector]

def dualCoord : DualMes C ≃ₗ[ℂ] ℂ where
  toFun d := d (vector C)
  invFun z := z • (coord C).toLinearMap
  left_inv d := by
    apply LinearMap.ext
    intro m
    change d (vector C) * coord C m = d m
    rw [mul_comm, ← smul_eq_mul, ← map_smul, expand]
  right_inv z := by
    change z * coord C (vector C) = z
    simp [vector]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (V D : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]

def testCoord : V ⊗[ℂ] Mes C ≃ₗ[ℂ] V :=
  (TensorProduct.congr (LinearEquiv.refl ℂ V) (coord C)).trans (TensorProduct.rid ℂ V)

def distCoord : D ⊗[ℂ] DualMes C ≃ₗ[ℂ] D :=
  (TensorProduct.congr (LinearEquiv.refl ℂ D) (dualCoord C)).trans (TensorProduct.rid ℂ D)

variable {V D}

/-- Pair a distribution with a test by contracting the dual Haar lines. -/
def pairing (L : D →ₗ[ℂ] Module.Dual ℂ V) :
    D ⊗[ℂ] DualMes C →ₗ[ℂ] Module.Dual ℂ (V ⊗[ℂ] Mes C) :=
  (testCoord C V).toLinearMap.dualMap.comp (L.comp (distCoord C D).toLinearMap)

theorem pairing_tmul (L : D →ₗ[ℂ] Module.Dual ℂ V) (d : D) (m : DualMes C) (f : V) (n : Mes C) :
    pairing C L (d ⊗ₜ[ℂ] m) (f ⊗ₜ[ℂ] n) = m n * L d f := by
  change L (dualCoord C m • d) (coord C n • f) = m n * L d f
  have hm : m n = coord C n * dualCoord C m := by
    change m n = coord C n • m (vector C)
    rw [← map_smul, expand]
  rw [map_smul, map_smul L, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hm, mul_assoc]

end Langlands.Endoscopy.GeometricTransfer.KOrbital
