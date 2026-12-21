import Langlands.Endoscopy.Weighted.DiagramEpsilonTorus
import Langlands.Endoscopy.Weighted.DiagramIntegralTransport
import Langlands.Endoscopy.Weighted.DiagramQuotientDescent
import Langlands.Endoscopy.Weighted.DiagramWeylCorrection

/-! # The two rational tori and the quotient of an unramified diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField Langlands.Geometry.Building
open LocalGalois.Separable

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "𝕂" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F 𝕂
local notation "𝔹" => CommGroupScheme.baseChange (algebraBaseMap F 𝕂)

/-- Integral reference tori and the geometric endoscopic quotient. The
Weyl comparison is on these tori, before the choice of a torsion point. -/
structure DiagramReference where
  G : GroupScheme (Spec (CommRingCat.of F))
  H : GroupScheme (Spec (CommRingCat.of F))
  redG : IsConnectedReductive G
  redH : IsConnectedReductive H
  M : IntegralModel ↥𝒪[F] F G
  N : IntegralModel ↥𝒪[F] F H
  redM : IsReductive M.group
  redN : IsReductive N.group
  θ : Aut G
  fixed : GroupScheme (Spec (CommRingCat.of F))
  incl : fixed ⟶ G
  neutral : IsConnectedFixed θ incl
  derived : GroupScheme (Spec (CommRingCat.of F))
  C : GroupScheme (Spec (CommRingCat.of F))
  i : derived ⟶ fixed
  p : C ⟶ derived
  cover : IsSimplyConnectedDerivedCover i p
  L : IntegralModel ↥𝒪[F] F C
  redL : IsReductive L.group
  integral : Nonempty (L.Hom M (p ≫ i ≫ incl))
  Hder : GroupScheme (Spec (CommRingCat.of F))
  Hsc : GroupScheme (Spec (CommRingCat.of F))
  j : Hder ⟶ H
  l : Hsc ⟶ Hder
  coverH : IsSimplyConnectedDerivedCover j l
  R : CommGroupScheme (Spec (CommRingCat.of F))
  T : CommGroupScheme (Spec (CommRingCat.of F))
  U : CommGroupScheme (Spec (CommRingCat.of F))
  r : R.toGrp ⟶ C
  t : T.toGrp ⟶ G
  u : U.toGrp ⟶ H
  maxR : IsMaximalTorus r
  maxT : IsMaximalTorus t
  maxU : IsMaximalTorus u
  P : IntegralModel ↥𝒪[F] F R.toGrp
  Q : IntegralModel ↥𝒪[F] F T.toGrp
  W : IntegralModel ↥𝒪[F] F U.toGrp
  modelR : IsIntersectedModel r P L
  modelT : IsIntersectedModel t Q M
  modelU : IsIntersectedModel u W N
  α : Aut T.toGrp
  restrict : t ≫ θ.asIso.hom = α.asIso.hom ≫ t
  ξ : baseChanged F 𝕂 T.toGrp ⟶ baseChanged F 𝕂 U.toGrp
  quotient : IsDiagramQuotient 𝕂 α (diagramExtensionPoints ξ)
  inertia : ∀ τ : separableInertia F, ∀ x,
    τ.val • diagramExtensionPoints ξ x = diagramExtensionPoints ξ (τ.val • x)
  weyl : DiagramWeylComparison (diagramFrobenius F) (affinePointsTarget R.toGrp r 𝔸).range
    (C.affinePointsTarget (p ≫ i ≫ incl) 𝔸) (affinePointsTarget T.toGrp t 𝔸)
    (affinePointsTarget U.toGrp u 𝔸) (diagramExtensionPoints ξ)

variable {F}

/-- `B` and `S` are respectively the tori `T♭` and `T₀`. The points `h`
and `g₀` live on the covers, and `π` is defined over the ground field. -/
structure DiagramIntegralPair (D : DiagramReference F) (ε : D.H.affinePoints 𝔸) where
  adj : Aut D.H
  acts : ∀ x, D.H.affinePointsTarget adj.asIso.hom 𝔸 x = ε * x * ε⁻¹
  extendsAdj : ∃ e : D.N.Hom D.N adj.asIso.hom, IsIso e.hom
  tame : DiagramTorsion (residueChar F) adj
  E : GroupScheme (Spec (CommRingCat.of F))
  k : E ⟶ D.H
  neutral : IsConnectedFixed adj k
  redE : IsConnectedReductive E
  ME : IntegralModel ↥𝒪[F] F E
  modelE : IsIntersectedModel k ME D.N
  B : CommGroupScheme (Spec (CommRingCat.of F))
  b : B.toGrp ⟶ E
  splitB : IsMaximallySplitMaximalTorus b
  maxB : IsMaximalTorus (b ≫ k)
  MB : IntegralModel ↥𝒪[F] F B.toGrp
  modelBE : IsIntersectedModel b MB ME
  modelB : IsIntersectedModel (b ≫ k) MB D.N
  unrB : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj B.toGrp)
  e : affinePoints B.toGrp 𝔸
  unitE : e ∈ unramifiedUnit MB
  tameE : DiagramTorsion (residueChar F) e
  epsilon : affinePointsTarget B.toGrp (b ≫ k) 𝔸 e = ε
  MH : IntegralModel ↥𝒪[F] F D.Hsc
  redMH : IsReductive MH.group
  integralH : Nonempty (MH.Hom D.N (D.l ≫ D.j))
  rationalH : MH.integralPoints = D.N.integralPoints.comap (rationalPoints.map (D.l ≫ D.j))
  unramifiedH : unramifiedUnit MH = (unramifiedUnit D.N).comap
    (D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸) ⊓
      (D.Hsc.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range
  h : D.Hsc.affinePoints 𝔸
  unitH : h ∈ unramifiedUnit MH
  d : (𝔹).obj B ≅ (𝔹).obj D.U
  conjH : GeometricLie.ConjugatesTori 𝕂 (b ≫ k) D.u
    (D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 h) d
  S : CommGroupScheme (Spec (CommRingCat.of F))
  s : S.toGrp ⟶ D.G
  maxS : IsMaximalTorus s
  MS : IntegralModel ↥𝒪[F] F S.toGrp
  modelS : IsIntersectedModel s MS D.M
  unrS : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj S.toGrp)
  g₀ : D.C.affinePoints 𝔸
  unitC : g₀ ∈ unramifiedUnit D.L
  unitG : D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 g₀ ∈ unramifiedUnit D.M
  c : (𝔹).obj S ≅ (𝔹).obj D.T
  conjG : GeometricLie.ConjugatesTori 𝕂 s D.t
    (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 g₀) c
  β : Aut S.toGrp
  restrict : s ≫ D.θ.asIso.hom = β.asIso.hom ≫ s
  π : S.toGrp ⟶ B.toGrp
  compare : (GroupScheme.baseChange (algebraBaseMap F 𝕂)).map π =
    CommGroupScheme.groupHom c.hom ≫ D.ξ ≫ CommGroupScheme.groupHom d.inv
  quotient : IsDiagramQuotient 𝕂 β (affinePointsTarget S.toGrp π 𝔸)

/-- Construction through the rational map (2) in the proof of §5.7(ii). -/
def DiagramUnramifiedToriStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (D : DiagramReference F),
    ∀ ε ∈ unramifiedUnit D.N, DiagramTorsion (residueChar F) ε →
    (∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F,
      (σ • ε) * ε⁻¹ ∈ Subgroup.center (D.H.affinePoints (CommAlgCat.of F (SeparableClosure F)))) →
    Nonempty (DiagramIntegralPair D ε)

end Langlands.Endoscopy.Weighted
