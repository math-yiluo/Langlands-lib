import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFormGradings
import Langlands.Representation.RealReductive.CompatibleComplexStructure

/-! # Complex structures on the Lie algebras of bilinear isometry groups -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm
open Langlands.RealReductive Langlands.Shimura Langlands.Shimura.KottwitzDual
open scoped _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ) G}

namespace FormLie
variable (F : FormLie R) (h : F.σ = AlgEquiv.refl)

include h in
theorem complex_smul_mem (z : ℂ) {X : Matrix (Fin N) (Fin N) ℂ} (hx : X ∈ R.lieAlgebra) :
    z • X ∈ R.lieAlgebra := by
  rw [F.mem] at hx ⊢
  intro i j
  specialize hx i j
  have hid (a : ℂ) : F.σ a = a := by rw [h]; rfl
  rw [hid] at hx
  rw [hid, Matrix.smul_apply, Matrix.smul_apply, smul_mul_assoc,
    mul_smul_comm, ← smul_add, hx, smul_zero]

/-- For a bilinear form the complex structure is entrywise multiplication by `i`. -/
def complexStructure (h : F.σ = AlgEquiv.refl) : R.CompatibleComplexStructure where
  J := {
    toFun := fun X => ⟨Complex.I • X.val, F.complex_smul_mem h _ X.property⟩
    map_add' := fun X Y => Subtype.ext (smul_add _ X.val Y.val)
    map_smul' := fun r X => Subtype.ext (smul_comm Complex.I r X.val) }
  sq X := by
    apply Subtype.ext
    change Complex.I • Complex.I • X.val = -X.val
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  bracket X Y := by
    apply Subtype.ext
    change ⁅Complex.I • X.val,Y.val⁆ = Complex.I • ⁅X.val,Y.val⁆
    rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  dagger X := by
    apply Subtype.ext
    change R.dagger (Complex.I • X.val) = -(Complex.I • R.dagger X.val)
    rw [F.dagger]
    change (Complex.I • X.val)ᴴ = -(Complex.I • X.valᴴ)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul]

end FormLie

open SplitBC

def bcComplexStructure (b : Family) (n : ℕ) : (bcComplex b n).CompatibleComplexStructure :=
  (bcLie b n ℂ (isPositive_ofStar_complexMatrix _)).complexStructure rfl

theorem bcComplex_smul_mem (b : Family) (n : ℕ) (z : ℂ) {X : Mat b n ℂ}
    (hx : X ∈ (bcComplex b n).lieAlgebra) : z • X ∈ (bcComplex b n).lieAlgebra :=
  (bcLie b n ℂ (isPositive_ofStar_complexMatrix _)).complex_smul_mem rfl z hx

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
