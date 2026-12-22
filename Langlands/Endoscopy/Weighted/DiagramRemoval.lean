import Langlands.Endoscopy.Weighted.DiagramCompactness
import Langlands.Endoscopy.Weighted.DiagramPowerLift

/-! # Removing the topologically unipotent factor of a rational diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The tori and transporters of a rational diagram, independently of its
two elements. The first transport `f` and the composite quotient `π` are
defined over the ground field. -/
structure DiagramFrame (D : DiagramReference F) where
  S : CommGroupScheme (Spec (CommRingCat.of F))
  S₀ : CommGroupScheme (Spec (CommRingCat.of F))
  U : CommGroupScheme (Spec (CommRingCat.of F))
  W : CommGroupScheme (Spec (CommRingCat.of F))
  s : S.toGrp ⟶ D.G
  s₀ : S₀.toGrp ⟶ D.G
  b : U.toGrp ⟶ D.H
  w : W.toGrp ⟶ S.toGrp
  maxS : IsMaximalTorus s
  maxS₀ : IsMaximalTorus s₀
  maxU : IsMaximalTorus b
  torus : IsTorus W.toGrp
  centralizer : (torusCentralizer (w ≫ s)).IsRepresentedBy s
  Gder : GroupScheme (Spec (CommRingCat.of F))
  Gsc : GroupScheme (Spec (CommRingCat.of F))
  j : Gder ⟶ D.G
  l : Gsc ⟶ Gder
  cover : IsSimplyConnectedDerivedCover j l
  g₁ : Gsc.affinePoints 𝔸
  g₀ : D.C.affinePoints 𝔸
  h : D.Hsc.affinePoints 𝔸
  f : S ≅ S₀
  c : (𝕋).obj S₀ ≅ (𝕋).obj D.T
  d : (𝕋).obj U ≅ (𝕋).obj D.U
  first : GeometricLie.ConjugatesTori Ω s s₀
    (Gsc.affinePointsTarget (l ≫ j) 𝔸 g₁) ((𝕋).mapIso f)
  second : GeometricLie.ConjugatesTori Ω s₀ D.t
    (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 g₀) c
  endoscopic : GeometricLie.ConjugatesTori Ω b D.u
    (D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 h) d
  β : Aut S.toGrp
  restrict : (CommGroupScheme.groupHom f.hom ≫ s₀) ≫ D.θ.asIso.hom =
    β.asIso.hom ≫ CommGroupScheme.groupHom f.hom ≫ s₀
  fixed : IsConnectedFixed β w
  π : S.toGrp ⟶ U.toGrp
  compare : (𝔹).map π = (𝔹).map (CommGroupScheme.groupHom f.hom) ≫
    CommGroupScheme.groupHom c.hom ≫ D.ξ ≫ CommGroupScheme.groupHom d.inv
  quotient : IsDiagramQuotient Ω β (affinePointsTarget S.toGrp π 𝔸)

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

/-- Rationality in the two twisted charts and the torus equation in the
same frame. `B.conj g` denotes conjugation by the inverse of `g`. -/
def DiagramFrame.Joins (P : DiagramFrame D) (O : DiagramOrigin Z B)
    (gamma : D.H.affinePoints 𝔸) (δ : X) : Prop :=
  Z.RationalH gamma ∧ Z.Rational ((B.chart O.δ).symm δ) ∧
  ∃ a : affinePoints P.S.toGrp 𝔸,
    δ = B.conj (P.Gsc.affinePointsTarget (P.l ≫ P.j) 𝔸 P.g₁)
      (B.left (affinePointsTarget P.S.toGrp (CommGroupScheme.groupHom P.f.hom ≫ P.s₀) 𝔸 a) O.δ) ∧
    gamma = affinePointsTarget P.S.toGrp (P.π ≫ P.b) 𝔸 a

/-- Twisted points joined to the given endoscopic point by a rational diagram. -/
def DiagramOrigin.diagramLocus (O : DiagramOrigin Z B) (gamma : D.H.affinePoints 𝔸) : Set X :=
  {δ | ∃ P : DiagramFrame D, P.Joins O gamma δ}

/-- Removing a commuting rational topologically unipotent factor preserves
the whole frame. In particular, absence of a diagram at `ε` forces the
diagram locus at `gamma` to be empty. -/
def DiagramRemovalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v},
    let A := CommAlgCat.of F (SeparableClosure F)
    letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
    letI : TopologicalSpace (D.H.affinePoints A) := D.H.affinePointsTopologicalSpace A
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    ∀ {B : TwistedSpace (D.G.affinePoints A) X} (O : DiagramOrigin Z B)
      (gamma : D.H.affinePoints A),
    (∀ (P : DiagramFrame D) δ, P.Joins O gamma δ → O.GeometricPair gamma δ) ∧
    ∀ (u₀ ε : D.H.affinePoints A), gamma = u₀ * ε → Commute u₀ ε →
    IsCompactElement gamma → IsMulCommutative (Subgroup.centralizer ({gamma} : Set _)) →
    (∀ σ : Γ, σ • u₀ = u₀) → IsTopUnipotent (residueChar F) u₀ →
    DiagramTorsion (residueChar F) ε →
    (∀ (P : DiagramFrame D) δ, P.Joins O gamma δ →
      ∃ x : affinePoints P.W.toGrp A, (∀ σ : Γ, σ • x = x) ∧
        affinePointsTarget P.W.toGrp (P.w ≫ P.π ≫ P.b) A x = u₀ ∧
        let eta := B.left (affinePointsTarget P.W.toGrp (P.w ≫ P.s) A x)⁻¹ δ
        P.Joins O ε eta ∧ DiagramTorsion (residueChar F) (diagramTwistedCoordinate B O.δ eta)) ∧
    (O.diagramLocus ε = ∅ → O.diagramLocus gamma = ∅)


end Langlands.Endoscopy.Weighted
