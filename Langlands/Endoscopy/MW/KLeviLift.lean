import Langlands.Endoscopy.MW.KLeviDescent
import Langlands.Endoscopy.MW.LeviCover

/-! # Lifting the Levi cocycles to the simply connected cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

/-- Surjectivity on first cohomology from the derived subgroup of the
inverse image of the Levi to that inverse image. -/
def LeviCover.LiftsCocycles {A : Component ℝ} {P : ParabolicPair A.G}
    (B : LeviCover A P) : Prop :=
  ∀ c : Gamma → (barSpec ℝ ⟶ B.pre.X), IsLocallyConstant c →
    (∀ σ τ, c (σ * τ) = c σ * (galArrow σ ≫ c τ)) →
    ∃ (y : barSpec ℝ ⟶ B.pre.X) (v : Cochain B.component), Frame.IsCocycle B.component v ∧
      ∀ σ, v σ ≫ B.δ.hom.hom = y * c σ * (galArrow σ ≫ y)⁻¹

namespace KLeviSpace
variable {K : KSpace} (L : KLeviSpace K) (i j : L.support)

abbrev Cover := LeviCover (K.family.component i.val) (L.part i).toParabolicPair

/-- A corrected comparison whose descent is induced by a Levi simply
connected cocycle, with equality already in the ambient simply connected group. -/
structure LiftedComparison (B : L.Cover i) extends L.Comparison i j where
  x : barSpec ℝ ⟶ (K.family.component i.val).sc.X
  projects : (K.family.component i.val).project x = g
  v : FixedCocycle B.component (L.part i).origin.actM
  upstairs : ∀ σ, v.val σ ≫ B.inclusion.hom.hom =
    x * K.frame.u i.val j.val σ * (galArrow σ ≫ x)⁻¹
  descent : toComparison.Descent (fun σ => B.component.project (v.val σ))

end KLeviSpace

/-- The lifting in the proof of MW I.3.5 (1), including the surjectivity in (2). -/
def KLeviLiftStatement : Prop :=
  (∀ (A : Component ℝ) (P : ParabolicPair A.G) (B : LeviCover A P), B.LiftsCocycles) ∧
  ∀ (K : KSpace) (L : KLeviSpace K) (i j : L.support) (B : L.Cover i),
    Nonempty (L.LiftedComparison i j B) ∧
    ∀ (C : L.Comparison i j) (c : Gamma → L.Geo i), C.Descent c →
      ∃ (D : L.LiftedComparison i j B) (m : L.Geo i),
        C.Change D.toComparison c (fun σ => B.component.project (D.v.val σ)) m

end Langlands.Endoscopy.MW
