import Langlands.Endoscopy.Weighted.DiagramCompactness
import Langlands.Endoscopy.Weighted.DiagramFixedIsogeny
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # The rational torus of the compact endoscopic element -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- The geometric endoscopic coordinate lies in a geometric maximal torus. -/
def DiagramReference.Toral (D : DiagramReference F) (gamma : D.H.affinePoints 𝔸) : Prop :=
  ∃ h t, gamma = MulAut.conj h (affinePointsTarget D.U.toGrp D.u 𝔸 t)

/-- The rational centralizer torus through the connected centralizer
of the torsion factor, with the rational topologically unipotent part. -/
structure DiagramCompactTorus (Q : DiagramUnramified O ε) (gamma u₀ : D.H.affinePoints 𝔸) where
  R : CommGroupScheme (Spec (CommRingCat.of F))
  j : R.toGrp ⟶ Q.pair.E
  maximal : IsMaximalTorus j
  ambient : IsMaximalTorus (j ≫ Q.pair.k)
  centralizer : Subgroup.centralizer ({gamma} : Set (D.H.affinePoints 𝔸)) =
    (affinePointsTarget R.toGrp (j ≫ Q.pair.k) 𝔸).range
  epsilon : ε ∈ (affinePointsTarget R.toGrp (j ≫ Q.pair.k) 𝔸).range
  u : rationalPoints R.toGrp
  unipotent : twistRationalMap F D.H (rationalPoints.map (j ≫ Q.pair.k) u) = u₀
  top : letI : IsAffineHom R.toGrp.X.hom := maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
        letI : IsAffine R.toGrp.X.left := isAffine_of_isAffineHom R.toGrp.X.hom
        letI : TopologicalSpace (rationalPoints R.toGrp) := rationalPointTopology F R.toGrp.X
        IsTopUnipotent (residueChar F) u
  bound : letI : IsAffineHom R.toGrp.X.hom := maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
          WaldspurgerGroupBound F R.toGrp

/-- Strong regularity and torality of the twisted rational endoscopic
coordinate descend its torus. The exponential bound comes from the
original Levi via the diagram quotient. -/
def DiagramCompactTorusStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    letI : IsAffineHom D.G.X.hom := D.redG.isAffineHom
    WaldspurgerGroupBound F D.G →
    let A := CommAlgCat.of F (SeparableClosure F)
    letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
    letI : TopologicalSpace (D.H.affinePoints A) := D.H.affinePointsTopologicalSpace A
    ∀ {Z : DiagramCentralCocycle D} {X : Type v}
      {B : TwistedSpace (D.G.affinePoints A) X} {O : DiagramOrigin Z B}
      {ε : D.H.affinePoints A} (Q : DiagramUnramified O ε)
      (gamma u₀ : D.H.affinePoints A),
    D.Toral gamma → Z.RationalH gamma →
    IsMulCommutative (Subgroup.centralizer ({gamma} : Set (D.H.affinePoints A))) →
    gamma = u₀ * ε → Commute u₀ ε →
    (∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, σ • u₀ = u₀) →
    IsTopUnipotent (residueChar F) u₀ → Nonempty (DiagramCompactTorus Q gamma u₀)


end Langlands.Endoscopy.Weighted
