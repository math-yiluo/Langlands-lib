import Langlands.Global.UnitaryFieldLocalization

/-!
# Localization of the signed unitary scheme at a split place

Select the first projection by its restriction to the quadratic number
field. Use this projection also on the standard self-dual block flags.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

set_option autoImplicit false

namespace Langlands.Global.UnitaryMatrixModel

open _root_.Langlands.Global _root_.Langlands.GroupScheme
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.SelfDualBlocks

/-- A split identification in all dimensions, with the projection specified
on the columns of each two by two block in base-field coordinates. -/
structure SplitComparison {K L F : Type u} [Field K] [NumberField K] [Field L] [Algebra K L]
    [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L)
    (i : Place K) (eF : F ≃+* placeCompletion K i) (j : L →+* F) where
  commutes : ∀ x, j (algebraMap K L x) = baseMap i eF x
  points : ∀ d : ℕ, GL (Fin d) F ≃ₜ* PlaceGroupPoints K (groupScheme β σ d) i
  projection : ∀ (d : ℕ) (g : GL (Fin d) F) (r s : Fin d) (b : Fin 2),
    let M := (HermitianIsometry.affinePointsEquiv (R := CommRingCat.of K)
      (gram β σ d) (basisScalars β d) (placeCompletion K i) (points d g)).val
    ∑ a : Fin 2, j (β a) * eF.symm (M.val (r, a) (s, b)) = g.val r s * j (β b)
  parabolic : ∀ (b : SplitBC.Family) (n : ℕ) (c : EvenOrthogonal.Cuts n)
      (g : GL (SplitBC.Index b n) F),
    points (SplitBC.size b n) g ∈
      ((standardParabolic β σ b n c).affinePointsTarget
        (standardParabolicHom β σ b n c) (placeCompletion K i)).range ↔
      g ∈ (shape (SplitBC.cutLabel b c)).parabolic F
  levi : ∀ (b : SplitBC.Family) (n : ℕ) (c : EvenOrthogonal.Cuts n)
      (g : GL (SplitBC.Index b n) F),
    points (SplitBC.size b n) g ∈
      ((standardLevi β σ b n c).affinePointsTarget
        (standardLeviHom β σ b n c ≫ standardParabolicHom β σ b n c)
        (placeCompletion K i)).range ↔
      g ∈ (shape (SplitBC.cutLabel b c)).leviSubgroup F
  unipotent : ∀ (b : SplitBC.Family) (n : ℕ) (c : EvenOrthogonal.Cuts n)
      (g : GL (SplitBC.Index b n) F),
    points (SplitBC.size b n) g ∈
      ((standardUnipotent β σ b n c).affinePointsTarget
        (standardUnipotentHom β σ b n c ≫ standardParabolicHom β σ b n c)
        (placeCompletion K i)).range ↔
      g ∈ (shape (SplitBC.cutLabel b c)).unipotentSubgroup F

/-- The first projection identifies a split unitary localization with GL.
The embedding `j` selects either of the two places above `i`. -/
def SplitLocalizationStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L), σ ≠ 1 →
  ∀ (i : Place K) (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (eF : F ≃+* placeCompletion K i), Continuous eF → Continuous eF.symm →
  ∀ (j : L →+* F), (∀ x, j (algebraMap K L x) = baseMap i eF x) →
    Nonempty (SplitComparison β σ i eF j)

end Langlands.Global.UnitaryMatrixModel
