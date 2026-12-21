import Langlands.Endoscopy.Weighted.DiagramUnramifiedTori
import Langlands.Endoscopy.Weighted.TransportedTwist

/-! # Lifting the endoscopic point to an integral twisted coordinate -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "𝕂" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F 𝕂
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- The central discrepancy in reference torus coordinates and its
endoscopic image. The cocycle is trivial on inertia. -/
structure DiagramCentralCocycle (D : DiagramReference F) where
  z : TwistedConjugacy.Cocycle Γ (affinePoints D.T.toGrp 𝔸)
  continuous : IsLocallyConstant z.val
  unramified : ∀ τ : separableInertia F, z.val τ.val = 1
  tame : ∀ σ, DiagramTorsion (residueChar F) (z.val σ)
  center : ∀ σ, affinePointsTarget D.T.toGrp D.t 𝔸 (z.val σ) ∈
    Subgroup.center (D.G.affinePoints 𝔸)
  centerH : ∀ σ, affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ (z.val σ)) ∈
    Subgroup.center (D.H.affinePoints 𝔸)

variable {D : DiagramReference F}

/-- Rationality in the chart with geometric origin `θ`. -/
def DiagramCentralCocycle.Rational (Z : DiagramCentralCocycle D) (x : D.G.affinePoints 𝔸) : Prop :=
  ∀ σ : Γ, σ • x = affinePointsTarget D.T.toGrp D.t 𝔸 (Z.z.val σ) * x

/-- Rationality on the endoscopic side. -/
def DiagramCentralCocycle.RationalH (Z : DiagramCentralCocycle D) (ε : D.H.affinePoints 𝔸) : Prop :=
  ∀ σ : Γ, σ • ε = affinePointsTarget D.U.toGrp D.u 𝔸
    (diagramExtensionPoints D.ξ (Z.z.val σ)) * ε

/-- The lift, its transform in the reference torus and its integral
coordinate relative to any rational integral origin of the twisted space. -/
structure DiagramTorsionPoint (Z : DiagramCentralCocycle D) {ε : D.H.affinePoints 𝔸}
    (P : DiagramIntegralPair D ε) where
  ρ : affinePoints P.S.toGrp 𝔸
  unit : ρ ∈ unramifiedUnit P.MS
  tame : DiagramTorsion (residueChar F) ρ
  lift : affinePointsTarget P.S.toGrp P.π 𝔸 ρ = P.e
  rational : Z.Rational (affinePointsTarget P.S.toGrp P.s 𝔸 ρ)
  ν : affinePoints D.T.toGrp 𝔸
  transform : ν = diagramExtensionPoints (CommGroupScheme.groupHom P.c.hom) ρ
  unitν : ν ∈ unramifiedUnit D.Q
  tameν : DiagramTorsion (residueChar F) ν
  image : diagramExtensionPoints D.ξ ν = diagramExtensionPoints (CommGroupScheme.groupHom P.d.hom) P.e
  integral : ∀ x ∈ unramifiedUnit D.M, Z.Rational x →
    ∃ y ∈ D.M.integralPoints,
      affinePointsTarget P.S.toGrp P.s 𝔸 ρ = twistRationalMap F D.G y * x

/-- The lift can be chosen on any of the integral pairs for `ε`. -/
def DiagramTorsionCoordinateStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    (Z : DiagramCentralCocycle D) {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))},
    Z.RationalH ε → ∀ P : DiagramIntegralPair D ε, Nonempty (DiagramTorsionPoint Z P)

end Langlands.Endoscopy.Weighted
