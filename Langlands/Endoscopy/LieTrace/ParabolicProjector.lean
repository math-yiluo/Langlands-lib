import Langlands.Endoscopy.LieKernel.StationaryNorm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalParabolicOrbitCoordinates

/-! # A maximal-parabolic projector with exponential decay off its line -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme HarishChandraSchwartz Matrix
open Langlands.AlgebraicGeometry.PointTopology Langlands.BruhatTits.Cartan
open scoped _root_.CategoryTheory.MonObj LieKernel.Stationary.Norms
universe u

/-- A matrix representation on rational points, a projector with the two
parabolic scalar laws, and an omitted-root estimate in a compact-adapted basis. -/
def ParabolicProjectorStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G), IsConnectedReductive G → IsMaximalSplitTorus i →
    ∀ (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (α : characterLattice T), α ∈ simpleRelativeRoots i ν →
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ (K : Subgroup (rationalPoints G)), IsCompact (K : Set (rationalPoints G)) →
    ∃ (m n : ℕ) (ρ : MatrixRepresentation G (Fin (m + 1))) (j : Fin (m + 1))
      (U : Matrix (Fin (m + 1)) (Fin (n + 1)) F) (V : Matrix (Fin (n + 1)) (Fin (m + 1)) F)
      (σ : rationalPoints G →* GL (Fin (n + 1)) F) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
      (ζ : cocharacterLattice T) (χ : rationalCharacters T.toGrp) (C δ : ℝ),
      let cochar := CommGroupScheme.groupHom ζ ≫ i
      let r := fun g => (ρ.rationalMatrix g).val j j
      IsStandardCocharacter i ν (simpleRelativeRoots i ν \ {α}) ζ ∧
      ρ.HasExactCoordinateLineStabilizer
        (standardParabolic i ν (simpleRelativeRoots i ν \ {α})) j ∧
      0 < C ∧ 0 < δ ∧ P ≠ 0 ∧ P * P = P ∧
      Continuous (fun g => (σ g).val) ∧ (∀ k ∈ K, glNorm (σ k) ≤ 1) ∧
      V * U = 1 ∧
      LinearMap.range U.mulVecLin =
        Submodule.span F (Set.range fun g => (ρ.rationalMatrix g).val.col j) ∧
      (∀ g, (σ g).val = V * (ρ.rationalMatrix g).val * U) ∧
      (∀ g ∈ (Dynamic.parabolic cochar).rationalPoints, (σ g).val * P = r g • P) ∧
      (∀ g ∈ (Dynamic.parabolic (Dynamic.oppositeCocharacter cochar)).rationalPoints,
        P * (σ g).val = r g • P) ∧
      (∀ g ∈ (Dynamic.unipotent cochar).rationalPoints, r g = 1) ∧
      (∀ g ∈ (Dynamic.unipotent (Dynamic.oppositeCocharacter cochar)).rationalPoints, r g = 1) ∧
      (∀ a, r (rationalPoints.map i a) = (rationalCharacterEval χ a : F)) ∧
      ∀ a : rationalPoints T.toGrp,
        (∀ β ∈ simpleRelativeRoots i ν, 0 ≤ RenardLeviCones.characterOrder T β a) →
        let t := rationalPoints.map i a⁻¹
        entryNorm ((σ t).val - r t • P) ≤
          C * ‖r t‖ * Real.exp (-δ * (RenardLeviCones.characterOrder T α a : ℝ))

end Langlands.Endoscopy.LieTrace
