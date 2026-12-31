import Langlands.Endoscopy.Weighted.CurveFrameLang
import Langlands.Endoscopy.Weighted.GeometricOrbitIndex

/-! # Geometric branches of the curve frame diagram -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Endoscopy.Weighted.CurveFrame
open FrameDiagram CyclicTwists
variable {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] (δ : ∀ x : Places X, Coordinate X x.val)
  (x : Places X) (H : GroupScheme X.left)

attribute [local instance] placeAlgebra

/-- The degree written as a successor, with the residue field embedded at the first branch. -/
structure BranchChoice (n : ℕ) where
  degree : Module.finrank k (X.left.residueField x.val) = n + 1
  embedding : X.left.residueField x.val →ₐ[k] AlgebraicClosure k

theorem branches_exist : ∃ n, Nonempty (BranchChoice X x n) := by
  have := place_finite X x
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Module.finrank_pos (R := k) (M := X.left.residueField x.val)).ne'
  exact ⟨n,⟨hn,IsAlgClosed.lift⟩⟩

namespace BranchChoice
variable {X x} {n : ℕ} (B : BranchChoice X x n)

local notation "K₀" => X.left.residueField x.val
local notation "Ω₀" => AlgebraicClosure k
local notation "A₀" => atPoint X x.val (coeffs k)
local notation "D₀" => discGroup X δ x H
local notation "H₀" => familyGroup X H (GeometricPicard.test k)

/-- The common coefficient algebra for all the branches of a closed point. -/
abbrev coeff : CommAlgCat.{u} K₀ :=
  letI := B.embedding.toRingHom.toAlgebra
  CommAlgCat.of K₀ Ω₀

private local instance finiteResidue : Finite (X.left.residueField x.val) := by
  have := place_finite X x
  exact Module.finite_of_finite k

/-- Projection on coefficients, in the cyclic order determined by the chosen embedding. -/
def project (i : Fin (n+1)) : A₀ ⟶ B.coeff := by
  letI := B.embedding.toRingHom.toAlgebra
  letI : IsScalarTower k K₀ Ω₀ := IsScalarTower.of_algebraMap_eq fun z => (B.embedding.commutes z).symm
  exact CyclicDisc.projection k K₀ Ω₀ B.degree i

/-- The geometric Frobenius relative to this place. -/
def returnMap : B.coeff ⟶ B.coeff := by
  letI := B.embedding.toRingHom.toAlgebra
  letI : IsScalarTower k K₀ Ω₀ := IsScalarTower.of_algebraMap_eq fun z => (B.embedding.commutes z).symm
  letI : Algebra.IsAlgebraic K₀ Ω₀ := Algebra.IsAlgebraic.tower_top (K := k) K₀
  exact CyclicDisc.residueFrob K₀ Ω₀

variable [IsAffineHom H.X.hom]

private local instance affineDisc : IsAffine (discGroup X δ x H).X.left := by
  have : IsAffineHom (discGroup X δ x H).X.hom :=
    DynamicBaseSmoothConnected.isAffineHom_baseChange (coordMap X δ x)
  exact isAffine_of_isAffineHom (discGroup X δ x H).X.hom

/-- Split the puncture of a place into its geometric branches. -/
def chart : (punct X δ x ⟶ (H₀).X) ≃* (Fin (n+1) → (Loop.loop D₀).obj B.coeff) := by
  letI := B.embedding.toRingHom.toAlgebra
  letI : IsScalarTower k K₀ Ω₀ := IsScalarTower.of_algebraMap_eq fun z => (B.embedding.commutes z).symm
  exact (loops X δ x H).trans (CyclicDisc.loopCycle k K₀ Ω₀ B.degree D₀)

theorem chart_apply (a : punct X δ x ⟶ (H₀).X) (i : Fin (n+1)) :
    B.chart δ H a i = (Loop.loop D₀).map (B.project i) (loops X δ x H a) := rfl

theorem chart_integral (a : punct X δ x ⟶ (H₀).X) :
    (∀ i, B.chart δ H a i ∈ Loop.integral D₀ B.coeff) ↔
      ∃ d : disc X δ x ⟶ (H₀).X, incl X δ x ≫ d = a := by
  let := B.embedding.toRingHom.toAlgebra
  have : IsScalarTower k K₀ Ω₀ := IsScalarTower.of_algebraMap_eq fun z => (B.embedding.commutes z).symm
  exact (CyclicDisc.loopCycle_integral k K₀ Ω₀ B.degree D₀ (loops X δ x H a)).symm.trans
    (loops_integral X δ x H a)

variable [IsSeparated X.hom] [IsIntegral (geom X)] [NoetherianSpace (geom X)]

theorem chart_frob (a : punct X δ x ⟶ (H₀).X) :
    B.chart δ H (Change.scalar H ((frobChange X δ).puncture x) a) =
      rotate n ((Loop.loop D₀).map B.returnMap).hom (B.chart δ H a) := by
  let := B.embedding.toRingHom.toAlgebra
  have : IsScalarTower k K₀ Ω₀ := IsScalarTower.of_algebraMap_eq fun z => (B.embedding.commutes z).symm
  have : Algebra.IsAlgebraic K₀ Ω₀ := Algebra.IsAlgebraic.tower_top (K := k) K₀
  unfold chart frobChange
  rw [MulEquiv.trans_apply,loops_change]
  exact CyclicDisc.loopCycle_frob k K₀ Ω₀ B.degree D₀ (loops X δ x H a)

theorem chart_rational [LocallyOfFiniteType (H₀).X.hom] (p : generic X ⟶ (H₀).X)
    (i : Fin (n+1)) :
    (baseChangePointsEquiv (coordMap X δ x) H (Loop.puncturedSpec B.coeff)
      (B.chart δ H ((rationalAdeles X δ H₀ p).val x) i)).left =
      (Loop.puncturedSpecMap (B.project i)).left ≫ (branch X δ x).left ≫
        (baseChangePointsEquiv (family X (GeometricPicard.test k)).hom H (generic X) p).left :=
  loops_rational X δ x H (B.project i) p

end BranchChoice
end Langlands.Endoscopy.Weighted.CurveFrame
