import Langlands.Endoscopy.Weighted.DiagramCentralizerPinnings
import Langlands.Endoscopy.Weighted.DiagramParabolicMatching
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # The original parabolic and its Levi in the matching construction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v z t

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3200

variable {F : Type} [Field F]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {s c h b₀ g w : DiagramPinned F (SeparableClosure F)} {L : DiagramLieData s c h b₀ g}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)

variable {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} {Q : DiagramUnramified O ε}
  {U : DiagramReferenceCoordinates D L.D s.datum}

local notation "β" => algebraBaseMap F (SeparableClosure F)

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type t} {B₀ : TwistedSpace (rationalPoints G) Y} {U₀ : TwistedUnit B₀}
  {iM : D.G ⟶ G} {T₀ : TwistedLeviModel B₀ U₀ iM}
  {H₀ : Type z} [Group H₀] [TopologicalSpace H₀] {r₀ : rationalPoints G →* H₀} {j₀ : Y → H₀}
  {P₀ : CentralizerPoint T₀ r₀ j₀} {V : DiagramOriginalDirection Q P₀}

namespace DiagramOriginalDirection.CentralizerData

variable {n : DiagramPinned F (SeparableClosure F)} {ν : g.datum.Y}

/-- Comparison of the rational lower face with the original intersection,
after base change. The inner comparison of Levi factors fits the given
ambient comparison. -/
structure OriginalFace (A : V.CentralizerData L U) (N : DiagramStandardFace g n ν) where
  parabolic :
    ((Dynamic.parabolic (CommGroupScheme.groupHom N.cochar ≫ g.pin.inclusion)).baseChange β).comap
        A.target.pinned.groupIso.hom =
      ((SubgroupFunctor.range ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T₀.p ≫
        T₀.ambient.genericIso.hom)).comap P₀.incl).baseChange β
  levi : ((SubgroupFunctor.range N.incl).baseChange β).comap A.target.pinned.groupIso.hom =
    (SubgroupFunctor.range V.i).baseChange β
  iso : (𝔹).obj n.group ≅ (𝔹).obj Q.point.twist.D
  inner : DiagramInnerComparison iso
  square : iso.hom ≫ (𝔹).map V.i ≫ A.target.pinned.groupIso.hom = (𝔹).map N.incl

variable (A : V.CentralizerData L U) (E : DiagramOriginalBorel T₀ U)

/-- A realization of the face of the transported direction has the
prescribed parabolic and Levi, even when its cocharacter is different. -/
def originalFace (W : U.Comparison Q) (hπ : U.projection = L.T.π)
    (q : DiagramParabolicLift L w) (hg : g.RationalChamber)
    (N : DiagramStandardFace g n ν)
    (hp : Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ g.pin.toSplitPinning.inclusion) =
      Dynamic.parabolic (CommGroupScheme.groupHom (A.restriction E).y ≫
        g.pin.toSplitPinning.inclusion))
    (hc : Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ g.pin.toSplitPinning.inclusion) =
      Dynamic.centralizer (CommGroupScheme.groupHom (A.restriction E).y ≫
        g.pin.toSplitPinning.inclusion)) :
    A.OriginalFace N := by
  let S := A.restriction E
  let C := S.comparison W hπ q hg
  have hN := DiagramAmbientComparisons.geometric N
  rw [hc] at hN
  let e := hN.isoOfIsRepresentedBy C.centralizer
  have he : e.hom ≫ C.j = (𝔹).map N.incl := hN.isoOfIsRepresentedBy_hom_comp C.centralizer
  refine ⟨?_, ?_, e, DiagramAmbientComparisons.inner_comparison C.centralizer
    C.inner N.incl e he, he⟩
  · rw [← V.intersection, ← Dynamic.parabolic_baseChange, Dynamic.baseChangeCocharacter_comp,
      ← cocharacterLattice.groupHom_baseChange_dynamic, N.lift]
    change (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫
      g.pin.toSplitPinning.inclusion)).comap S.right.hom =
        (Dynamic.parabolic (CommGroupScheme.groupHom S.x ≫ Q.torus.a ≫ S.i)).baseChange β
    rw [hp, ← S.transport_direction, ← Dynamic.parabolic_eq_comap_of_iso,
      ← Dynamic.parabolic_baseChange, Dynamic.baseChangeCocharacter_comp,
      ← cocharacterLattice.groupHom_baseChange_dynamic]
  · rw [N.centralizer.2, ← Dynamic.centralizer_baseChange, Dynamic.baseChangeCocharacter_comp,
      ← cocharacterLattice.groupHom_baseChange_dynamic, N.lift]
    change (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫
      g.pin.toSplitPinning.inclusion)).comap S.right.hom =
        (SubgroupFunctor.range S.i).baseChange β
    rw [hc, ← S.transport_direction, ← Dynamic.centralizer_eq_comap_of_iso, S.original.2,
      ← Dynamic.centralizer_baseChange, Dynamic.baseChangeCocharacter_comp,
      ← cocharacterLattice.groupHom_baseChange_dynamic]

/-- Apply the matching construction with the original direction. Each
realization of the selected lower face admits the same comparison of
parabolics, including one chosen after integral realignment. -/
theorem matching [IsTopologicalGroup H] [T2Space H]
    (construction : DiagramMatchingConstructionStatement.{a,b,d,e,m,v})
    (coordinates : DiagramUnramifiedCoordinatesStatement.{v})
    {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
    {M : DiagramLeviModel C} {j : P.L.rows.regular}
    (hw : WaldspurgerGroupBound F D.G) (hu : Nonempty (AmbientUnitPosition P R.i R.x))
    (hm : DiagramRowModel C M j) (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (T : RegularDiagramFibre O (C.target (P.L.q j.val)))
    {J : DiagramJordan D (C.target (P.L.q j.val))} (I : IntegralRepresentative O J)
    {Q : DiagramUnramified O I.J.ε} {V : DiagramOriginalDirection Q P₀}
    (A : V.CentralizerData L U) (E : DiagramOriginalBorel T₀ U)
    (q : DiagramParabolicLift L w)
    (hw' : w.RationalChamber) (hg : g.RationalChamber) (hs : IsQuasiSplit s.group)
    (hb : IsQuasiSplit b₀.group) (ht : U.θ = L.T.θ) (hπ : U.projection = L.T.π)
    (hr : DiagramReferenceRegular L U Q.coordinate.ν (C.target (P.L.q j.val))) :
    ∃ (d : DiagramLeviPosition L w), Nonempty (DiagramMatchingConstruction C M j I.J Q U d) ∧
      d.π = q.π ∧ d.e = q.e ∧ d.index = q.index ∧
      ∀ n, ∀ N : DiagramStandardFace g n (L.C.e (d.e.symm d.ν)), Nonempty (A.OriginalFace N) := by
  obtain ⟨W⟩ := coordinates Q U
  let S := A.restriction E
  let a₀ := (S.direction W hπ q hg).parabolic W hπ q
  obtain ⟨d, heπ, he, hi, hP, hC, ⟨a₁⟩⟩ := a₀.position
  refine ⟨d, construction C M j hw hu hm hp hd T I Q U d hw' hg hs hb ht hπ a₁.comparisons hr,
    heπ, he, hi, fun _ N => ⟨A.originalFace E W hπ q hg N hP hC⟩⟩


end DiagramOriginalDirection.CentralizerData
end Langlands.Endoscopy.Weighted
