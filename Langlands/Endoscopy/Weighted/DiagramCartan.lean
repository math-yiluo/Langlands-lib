import Langlands.Endoscopy.Weighted.DiagramActions
import Langlands.Endoscopy.Weighted.RegularOrbit

/-! # Evaluating the inverse diagram map on characters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection
open scoped TensorProduct

/-- Scalar extension of the perfect pairing, written as a point of the toral Lie algebra. -/
def diagramToralPoint (D : BasedDatum.{0,0,0}) (K : Type) [Field K] :
    (K ⊗[ℤ] D.Y) →ₗ[K] ToralPoint D K :=
  LinearMap.liftBaseChange K
    ((LinearMap.llcomp ℤ D.X ℤ K (Algebra.linearMap ℤ K)).comp D.datum.flip.toLinearMap)

/-- Evaluation on the full character lattice of the connected centre. -/
def diagramCenterPoint (G : BasedDatum.{0,0,0}) (K : Type) [Field K] :
    DiagramCenter K G →ₗ[K] (Module.Dual ℤ (centralLattice G) →ₗ[ℤ] K) :=
  LinearMap.liftBaseChange K
    ((LinearMap.llcomp ℤ (Module.Dual ℤ (centralLattice G)) ℤ K
      (Algebra.linearMap ℤ K)).comp (Module.Dual.eval ℤ (centralLattice G)))

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T}

/-- The barred endoscopic component, before adding the ambient central term. -/
def diagramBarredCoordinates (K : Type) [Field K] (C : DiagramAmbient P H G) :
    (K ⊗[ℤ] B.Y) × DiagramCenter K H →ₗ[K] K ⊗[ℤ] H.Y :=
  ((C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap).baseChange K).coprod
    ((centralLattice H).subtype.baseChange K)

/-- Character map dual to projection from the barred torus and the ambient centre. -/
def IsDiagramTranspose (C : DiagramAmbient P H G)
    (φ : D'.X →+ H.X × Module.Dual ℤ (centralLattice G)) : Prop :=
  ∀ χ a (b : centralLattice G),
    D'.datum.toLinearMap χ (T.π (T.f (C.h a) + C.g b.val)) =
      H.datum.toLinearMap (φ χ).1 a + (φ χ).2 b

/-- The semisimple block is the toral transport in the direction from the
first group to the second, with the reciprocal root scales of the diagram.
The whole comparison is evaluation after the character map. -/
def DiagramCartanStatement : Prop :=
  ∀ {D D' E A B H G : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)
    (P : DiagramRootTable T) (C : DiagramAmbient P H G),
    DiagramSemisimple A → DiagramSemisimple B →
    ∀ (ψ : Isogeny A B), IsDiagramIsogeny P ψ →
    ∀ (K : Type) [Field K] [CharZero K] s z, IsDiagramSplitting K C s z →
      (∃! φ, IsDiagramTranspose C φ) ∧
      (∀ φ, IsDiagramTranspose C φ → ∀ x y,
        diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) =
          ((diagramToralPoint H K (diagramBarredCoordinates K C (s x, (z y).1))).coprod
            (diagramCenterPoint G K (z y).2)).comp φ.toIntLinearMap) ∧
      ToralUnits ψ K ∧
      (∀ h : ToralUnits ψ K, ∀ x,
        diagramToralPoint B K (s x) = toralTransport ψ K h (diagramToralPoint A K x)) ∧
      (∀ i x, diagramToralPoint B K (s x) (B.datum.root (P.matchRoot i)) =
        (P.multiplier i : K)⁻¹ * diagramToralPoint A K x (A.datum.root i)) ∧
      (∀ x, ToralRegular (diagramToralPoint A K x) ↔ ToralRegular (diagramToralPoint B K (s x))) ∧
      ∀ x x', toralOrbit Set.univ (diagramToralPoint A K x) =
          toralOrbit Set.univ (diagramToralPoint A K x') ↔
        toralOrbit Set.univ (diagramToralPoint B K (s x)) =
          toralOrbit Set.univ (diagramToralPoint B K (s x'))


end Langlands.Endoscopy.Weighted
