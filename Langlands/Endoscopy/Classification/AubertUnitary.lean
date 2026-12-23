import Langlands.Endoscopy.Classification.AubertUnitaryTwist

/-! # The unitary GL twist in rational matching coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open GaloisPointComparison BaseChange
open scoped PointInstances
universe u v w i g r o a b d

namespace PrincipalCuts.RestrictedGL

variable (n : ℕ) {F E : Type b} [Field F] [Field E] [Algebra F E] [Module.Finite F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)

section Topology
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [IsModuleTopology F E]

private def affine (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    letI := G.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of F) F)
    rationalPoints G ≃ₜ* G.affinePoints (CommAlgCat.of (CommRingCat.of F) F) := by
  letI := G.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of F) F)
  have he : (rationalCoeffEquiv F G : _ → _) = rationalPointsAffineHomeomorph G :=
    funext (rationalCoeffEquiv_eq F G)
  have hh := (rationalPointsAffineHomeomorph G).isHomeomorph
  rw [← he] at hh
  exact { toMulEquiv := rationalCoeffEquiv F G
          continuous_toFun := hh.continuous
          continuous_invFun := ((rationalCoeffEquiv F G).toEquiv.isHomeomorph_iff.mp hh).2 }

set_option maxRecDepth 2500 in
set_option maxHeartbeats 450000 in
/-- Continuous matrix coordinates using the tensor-unit comparison at the base field. -/
def matrix (n : ℕ) (F E : Type b) [Field F] [Field E] [Algebra F E] [Module.Finite F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [IsModuleTopology F E] :
    rationalPoints (scheme n F E) ≃ₜ* Langlands.GeneralLinear n E := by
  letI := (scheme n F E).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of F) F)
  letI := (SplitGL.scheme n E).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of E) E)
  let a := affine (scheme n F E)
  let w := AffineWeil.basePointsContinuousEquiv F E (SplitGL.scheme n E)
  let m := affinePointsHomeomorph (Fin n) (CommRingCat.of E) (CommAlgCat.of (CommRingCat.of E) E)
  exact { toMulEquiv := rationalMatrix n F E
          continuous_toFun := m.continuous.comp (w.continuous.comp a.continuous)
          continuous_invFun := a.symm.continuous.comp
            (w.symm.continuous.comp m.symm.continuous) }

theorem matrix_twist (x : rationalPoints (scheme n F E)) :
    matrix n F E (rationalPoints.mapEquiv (pinned n σ hσ) x) = glTwist σ n hσ (matrix n F E x) :=
  rationalMatrix_twist n σ hσ x

end Topology
end PrincipalCuts.RestrictedGL

namespace PacketTable.GLComparison
open PrincipalCuts.RestrictedGL
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    {F : Type b} [Field F] [Algebra F E.Carrier]

/-- Identify the matrix twist with the pinned twist for a specified coefficient involution. -/
def Unitary (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1) : Prop :=
  ∀ g, Y.X.θ g = glTwist σ x.G.degree hσ g

theorem Unitary.involutive {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {σ : E.Carrier ≃ₐ[F] E.Carrier} {hσ : σ * σ = 1} (h : Y.Unitary σ hσ) :
    Function.Involutive Y.X.θ := by
  intro g
  rw [h, h, glTwist_glTwist]

variable [Module.Finite F E.Carrier] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
/-- Matrix coordinates for restriction of scalars with one volume calibration at each key. -/
def unitaryCoordinates {σ : E.Carrier ≃ₐ[F] E.Carrier} {hσ : σ * σ = 1}
    (h : Y.Unitary σ hσ) :
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    ∀ [IsModuleTopology F E.Carrier] (P : Source (pinned x.G.degree σ hσ))
      (Ω : TopologicalSpace.PositiveCompacts (rationalPoints (scheme x.G.degree F E.Carrier))),
      P.dg Ω = (D.gl x).glGroup.haar
        ((fun y => Y.target (matrix x.G.degree F E.Carrier y)) '' (Ω : Set _)) →
      P.dg Ω = (D.gl z.original).glGroup.haar
        ((fun y => Y.source (matrix x.G.degree F E.Carrier y)) '' (Ω : Set _)) →
      Y.Coordinates P := by
  letI := H.topology
  letI := H.valuativeRel
  letI := H.localField
  intro _ P Ω v w
  exact ⟨matrix x.G.degree F E.Carrier, fun y =>
    (matrix_twist x.G.degree σ hσ y).trans (h _).symm, Ω, v, w⟩

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
