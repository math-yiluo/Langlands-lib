import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Endoscopy.Weighted.TransportedTwist
import Langlands.Galois.Local.SeparableInertiaDefinitions

/-! # The exponential graph on geometric orbits in matching descent -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology
open scoped GeometricLie

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω

/-- The matrix series and the scaled limit recovering the differential.
Both limits are taken in the separable closure with its local topology. -/
def DiagramExpPair (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (X : Additive (lieKernel G Ω)) (g : G.affinePoints 𝔸) : Prop :=
  letI : TopologicalSpace Ω := LocalGalois.Separable.sepClosureTopology F
  let p := residueChar F
  ∀ n : ℕ, ∀ ρ : MatrixRepresentation G (Fin n),
    let A := ρ.kernelDifferential Ω X
    let B : Matrix (Fin n) (Fin n) Ω := (ρ.affineMatrix 𝔸 g).val
    HasSum (fun m : ℕ => (m.factorial : Ω)⁻¹ • A ^ m) B ∧
      Tendsto (fun m : ℕ => ((p : Ω) ^ m)⁻¹ • (B ^ (p ^ m) - 1)) atTop (𝓝 A)

/-- An exponential on its exact geometric domain. Values outside the
domain play no role. -/
structure DiagramExponential (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] where
  exp : Additive (lieKernel G Ω) → G.affinePoints 𝔸
  domain : Set (Additive (lieKernel G Ω))
  graph : ∀ X g, DiagramExpPair G X g ↔ X ∈ domain ∧ exp X = g
  injective : Set.InjOn exp domain
  stable : ∀ a : G.affinePoints 𝔸, ∀ X ∈ domain, a • X ∈ domain
  conjugate : ∀ a : G.affinePoints 𝔸, ∀ X ∈ domain, exp (a • X) = a * exp X * a⁻¹
  invariant : ∀ σ : Ω ≃ₐ[F] Ω, ∀ X ∈ domain, σ • X ∈ domain
  galois : ∀ σ : Ω ≃ₐ[F] Ω, ∀ X ∈ domain, σ • exp X = exp (σ • X)

/-- The graph defines an equivariant injection and is functorial. Under
the rational exponential bound it restricts to the rational graph and
detects topological unipotence of rational points in the image. -/
def DiagramGeometricExpStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom],
    LocallyOfFiniteType G.X.hom →
    Nonempty (DiagramExponential G) ∧
    (∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
      (i : H ⟶ G) X g, DiagramExpPair H X g →
        DiagramExpPair G (Lie.targetMapLinear i (SeparableClosure F) X)
          (H.affinePointsTarget i (CommAlgCat.of F (SeparableClosure F)) g)) ∧
    (IsConnectedReductive G → WaldspurgerGroupBound F G →
      letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
      let j := twistRationalMap F G
      (∀ X g, DiagramExpPair G (GeometricLie.extend (SeparableClosure F) G X).val (j g) ↔
        IsTopNilpotent G X ∧ IsLieExponential G X g) ∧
      ∀ (E : DiagramExponential G) (g : rationalPoints G),
        j g ∈ E.exp '' E.domain ↔ IsTopUnipotent (residueChar F) g)


end Langlands.Endoscopy.Weighted
