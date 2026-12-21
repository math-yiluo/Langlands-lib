import Langlands.Endoscopy.Weighted.DiagramIntegralWeyl

/-! # The changed endoscopic projection and the same central cocycle -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField LocalGalois.Separable GaloisPointComparison

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramWeylMove

variable (A : DiagramWeylMove Q)

/-- The projection after replacing the two identifications. -/
def projection : baseChanged F Ω D.T.toGrp ⟶ baseChanged F Ω D.U.toGrp :=
  CommGroupScheme.groupHom A.w.inv ≫ D.ξ ≫ CommGroupScheme.groupHom A.w'.inv

/-- The new source identification induced by `n * g₀`. -/
def source : (𝕋).obj Q.pair.S ≅ (𝕋).obj D.T := Q.pair.c ≪≫ A.w

/-- The new endoscopic identification induced by `m⁻¹ * h`. -/
def target : (𝕋).obj Q.pair.B ≅ (𝕋).obj D.U := Q.pair.d ≪≫ A.w'.symm

/-- Conditions for the new projection to use the same reference groups
and central cocycle. -/
structure Compatible : Prop where
  quotient : IsDiagramQuotient Ω D.α (diagramExtensionPoints A.projection)
  inertia : ∀ τ : separableInertia F, ∀ x,
    τ.val • diagramExtensionPoints A.projection x = diagramExtensionPoints A.projection (τ.val • x)
  weyl : DiagramWeylComparison (diagramFrobenius F) (affinePointsTarget D.R.toGrp D.r 𝔸).range
    (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸) (affinePointsTarget D.T.toGrp D.t 𝔸)
    (affinePointsTarget D.U.toGrp D.u 𝔸) (diagramExtensionPoints A.projection)
  cocycle : ∀ σ, diagramExtensionPoints A.projection (Z.z.val σ) =
    diagramExtensionPoints D.ξ (Z.z.val σ)
  compare : (𝔹).map Q.pair.π =
    CommGroupScheme.groupHom A.source.hom ≫ A.projection ≫ CommGroupScheme.groupHom A.target.inv
  intertwine : (𝔹).map Q.pair.β.asIso.hom ≫ CommGroupScheme.groupHom A.source.hom =
    CommGroupScheme.groupHom A.source.hom ≫ (𝔹).map D.α.asIso.hom

variable {A} (P : A.Compatible)

/-- The new reference data on the same groups and integral models. -/
def Compatible.reference : DiagramReference F :=
  { D with ξ := A.projection, quotient := P.quotient, inertia := P.inertia, weyl := P.weyl }

/-- The original cocycle for the new reference data. -/
def Compatible.central : DiagramCentralCocycle P.reference where
  z := Z.z
  continuous := Z.continuous
  unramified := Z.unramified
  tame := Z.tame
  center := Z.center
  centerH := fun σ => by
    change affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints A.projection (Z.z.val σ)) ∈
      Subgroup.center (D.H.affinePoints 𝔸)
    rw [P.cocycle]
    exact Z.centerH σ

end DiagramWeylMove

/-- The new projection is compatible with the reference data and has
the very same endoscopic rational locus. -/
def DiagramWeylQuotientStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    {Q : DiagramUnramified O ε} (A : DiagramWeylMove Q),
    A.Compatible ∧ ∀ (P : A.Compatible) x, P.central.RationalH x ↔ Z.RationalH x


end Langlands.Endoscopy.Weighted
