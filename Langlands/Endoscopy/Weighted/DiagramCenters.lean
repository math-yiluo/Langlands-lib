import Langlands.Endoscopy.Weighted.DiagramIsogeny
import Langlands.Endoscopy.Weighted.CentralProjection.IsogenyDenominator

/-! # Splitting the diagram comparison on connected centres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection
open scoped TensorProduct

universe u
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T}

/-- The remaining maximal tori in the comparison. `H` and `G` refer to
the barred groups. `h` is induced by the inverse of the barred torus
identification from the ambient simply connected cover. -/
structure DiagramAmbient (P : DiagramRootTable T) (H G : BasedDatum.{0,0,0}) where
  g : G.Y →ₗ[ℤ] D.Y
  inj_g : Function.Injective g
  fixed : ∀ x, x ∈ LinearMap.range g ↔ diagramTwist (D := D) T.θ x = x
  e : E.Y →ₗ[ℤ] G.Y
  cover : LinearMap.range e = corootLattice G
  lift : ∀ x, g (e x) = T.f x
  h : H.Y ≃ₗ[ℤ] E.Y
  firstCover : LinearMap.range T.e₁.toIntLinearMap = corootLattice D'
  secondCover : LinearMap.range (h.symm.toLinearMap.comp T.e₂.toIntLinearMap) =
    corootLattice H
  firstIndex : A.I ≃ D'.I
  secondIndex : B.I ≃ H.I
  barredIndex : A.I → G.I
  first : ∀ i x, D'.datum.root' (firstIndex i) (T.π x) =
    ((P.row i).secondRootFactor * (P.row i).normFactor) •
      diagramRootSum (D := D) T.θ (P.d i) (P.ambient i) x
  barred : ∀ i y, G.datum.root' (barredIndex i) y =
    (P.row i).secondRootFactor • D.datum.root' (P.ambient i) (g y)
  second : ∀ i y, H.datum.root' (secondIndex (P.matchRoot i)) y =
    G.datum.root' (barredIndex i) (e (h y))

/-- Scalar extension of cocharacters of the connected centre. -/
abbrev DiagramCenter (k : Type u) [Field k] (C : BasedDatum.{0,0,0}) :=
  k ⊗[ℤ] ↥(centralLattice C)

variable (k : Type u) [Field k]

/-- The first torus in simply connected and central coordinates. -/
def diagramFirstCoordinates (T : DiagramTorusMaps D D' E A B) :
    (k ⊗[ℤ] A.Y) × DiagramCenter k D' →ₗ[k] k ⊗[ℤ] D'.Y :=
  (T.e₁.toIntLinearMap.baseChange k).coprod ((centralLattice D').subtype.baseChange k)

/-- Add the two central terms inside the barred ambient torus. -/
def diagramCentralSum (C : DiagramAmbient P H G) :
    DiagramCenter k H × DiagramCenter k G →ₗ[k] k ⊗[ℤ] G.Y :=
  ((C.e.comp (C.h.toLinearMap.comp (centralLattice H).subtype)).baseChange k).coprod
    ((centralLattice G).subtype.baseChange k)

/-- The second torus with its two central summands. -/
def diagramSecondCoordinates (C : DiagramAmbient P H G) :
    (k ⊗[ℤ] B.Y) × (DiagramCenter k H × DiagramCenter k G) →ₗ[k] k ⊗[ℤ] G.Y :=
  ((C.e.comp T.e₂.toIntLinearMap).baseChange k).coprod (diagramCentralSum k C)

/-- The block decomposition of the fixed-to-quotient inverse. -/
def IsDiagramSplitting (C : DiagramAmbient P H G)
    (s : (k ⊗[ℤ] A.Y) ≃ₗ[k] k ⊗[ℤ] B.Y)
    (z : DiagramCenter k D' ≃ₗ[k] DiagramCenter k H × DiagramCenter k G) : Prop :=
  ∀ x y, T.π.toIntLinearMap.baseChange k
    (C.g.baseChange k (diagramSecondCoordinates k C (s x, z y))) =
      diagramFirstCoordinates k T (x, y)

/-- In characteristic zero the diagram splits, and its semisimple
restriction has the prescribed reciprocal coroot multipliers. -/
def DiagramCentersStatement : Prop :=
  ∀ {D D' E A B H G : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)
    (P : DiagramRootTable T) (C : DiagramAmbient P H G),
    DiagramSemisimple A → DiagramSemisimple B →
    ∀ (k : Type u) [Field k] [CharZero k],
      Function.Bijective (diagramFirstCoordinates k T) ∧
      Function.Bijective (diagramSecondCoordinates k C) ∧
      ∃! q : ((k ⊗[ℤ] A.Y) ≃ₗ[k] k ⊗[ℤ] B.Y) ×
          (DiagramCenter k D' ≃ₗ[k] DiagramCenter k H × DiagramCenter k G),
        IsDiagramSplitting k C q.1 q.2 ∧
        (∀ i, q.1 ((1 : k) ⊗ₜ[ℤ] A.datum.coroot i) =
          (P.multiplier i : k)⁻¹ • ((1 : k) ⊗ₜ[ℤ] B.datum.coroot (P.matchRoot i))) ∧
        ∀ j, IsDiagramInverse (D := D) (D' := D') k T.θ T.π j →
          ∀ x y, j (diagramFirstCoordinates k T (x, y)) =
            C.g.baseChange k (diagramSecondCoordinates k C (q.1 x, q.2 y))


end Langlands.Endoscopy.Weighted
