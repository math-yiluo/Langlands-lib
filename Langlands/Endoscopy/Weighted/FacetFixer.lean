import Langlands.Endoscopy.Weighted.FacetCompact
import Langlands.Endoscopy.Weighted.FacetBase
import Langlands.Endoscopy.Weighted.TameGradingProof

/-! # Full fixer in split Lie coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ}

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

theorem Chart.Coordinates.splitBound_iff (f : C.Coordinates) (v : ToralPoint D ℚ)
    (d : ℚ) (X : RationalLie.Space C.G) :
    C.splitBound v d (GeometricLie.extend Ω C.G X).val ↔ X ∈ f.lattice v d := by
  rw [f.mem_lattice, ← f.spec]
  simp only [Chart.splitBound, LinearEquiv.symm_apply_apply]
  have eq (z : B.tameField) (c : ℚ) :
      ((c : ℝ) : WithTop ℝ) ≤ ν z.val ↔ (c : WithTop ℚ) ≤ P.graded.val z := by
    rw [← P.val_eq]
    exact ratToRealTop_le_iff (a := (c : WithTop ℚ)) (b := P.graded.val z)
  exact and_congr (forall_congr' fun χ => eq ((f.coords X).1 χ) d)
    (forall_congr' fun a => eq ((f.coords X).2 a) (rootDepth v d a))

/-- The compact subgroup is exactly the full fixer. -/
def Compact.Full {f : C.Coordinates} {M : Residual t v} (U : Compact f M) : Prop :=
  ∀ g, g ∈ U.K ↔ C.Fixes v g

end Langlands.Endoscopy.Weighted.Facet
