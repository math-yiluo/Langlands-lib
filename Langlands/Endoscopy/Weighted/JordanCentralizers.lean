import Langlands.Endoscopy.Weighted.JordanConjugate
import Langlands.Endoscopy.Weighted.JordanAction
import Langlands.Endoscopy.Weighted.DiagramCompactTorus
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Descent by the neutral centralizers in the regular stable class -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField Langlands.Geometry.Building
open CentralProjection Nonstandard RationalLie

universe v w e k a b d s t u z r m o h l

section Field
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type o}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- The reference lift witnesses torality on the endoscopic side. -/
theorem RegularDiagramFibre.toral (T : RegularDiagramFibre O gamma) : D.Toral gamma :=
  ⟨T.h, diagramExtensionPoints D.ξ T.a, T.target⟩

namespace DiagramJordan

/-- The unramified test is on the connected centralizer over the ground field. -/
def Centralizer.HasModel {Q : DiagramJordan D gamma} (C : Q.Centralizer) : Prop :=
  IsQuasiSplit C.group ∧ ∃ M : IntegralModel ↥𝒪[F] F C.group, IsReductive M.group

/-- Specialization of the torus coordinate input to the torsion centralizers
of a fixed reference datum. -/
def Coordinates (D : DiagramReference F) : Prop :=
  ∀ {x : D.H.affinePoints 𝔸} (Q : DiagramJordan D x) (C : Q.Centralizer), C.HasModel →
    ∃ P : TorsionPosition D Q.ε, Nonempty (P.AdjointCoordinates
      (C.group.affinePointsTarget C.incl 𝔸).range)

/-- Every rational representative has a neutral torsion centralizer
failing the unramified test. -/
def RamifiedClass (Q : DiagramJordan D gamma) (T : RegularDiagramFibre O gamma)
    (hr : Z.RationalH gamma) : Prop :=
  ∀ (y : D.H.affinePoints 𝔸) (hy : Z.RationalH (MulAut.conj y gamma)),
    ∃ C : (Q.conjugate T hr y hy).Centralizer, ¬ C.HasModel

theorem alternatives (Q : DiagramJordan D gamma) (T : RegularDiagramFibre O gamma)
    (hr : Z.RationalH gamma)
    (hH : letI : IsAffineHom D.H.X.hom := D.redH.isAffineHom
          WaldspurgerGroupBound F D.H)
    (ht : Coordinates D) (hw : DiagramWeylLangStatement.{0}) (hd : DiagramRemovalStatement.{0,o})
    (he : DiagramExistenceStatement.{o}) (hg : DiagramGeometricClassStatement.{0,o})
    (hp : D.HasPinning) (hdir : HasFixedRegularDirection D.t D.α) :
    Q.RamifiedClass T hr ∨ Nonempty (IntegralRepresentative O Q) := by
  by_cases h : ∃ (y : D.H.affinePoints 𝔸) (hy : Z.RationalH (MulAut.conj y gamma))
      (C : (Q.conjugate T hr y hy).Centralizer), C.HasModel
  · obtain ⟨y, hy, C, hC⟩ := h
    obtain ⟨P, ⟨A⟩⟩ := ht _ C hC
    obtain ⟨V⟩ := (Q.conjugate T hr y hy).representative (T.conjugate y) hy P A
      (C.neutral hH) hw hd he hg hp hdir
    exact .inr (Q.combine T hr y hy V hd he hg hp hdir)
  · refine .inl fun y hy => ?_
    obtain ⟨C⟩ := (Q.conjugate T hr y hy).exists_centralizer hy hH
    exact ⟨C, fun hC => h ⟨y, hy, C, hC⟩⟩

end DiagramJordan
end Field

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular} {N : ℕ}

local notation "𝕜" => LocalField.ResidueField U.F

namespace DiagramArgument
variable (A : DiagramArgument.{e,a,b,d,m,o} U P)
attribute [local instance] targetTopology

/-- Geometric hypotheses at one argument. Only the ramified rows and
the integral diagram rows require cover data. -/
structure Centralizers (j : P.L.rows.regular) (N : ℕ) : Prop where
  boundG : letI : IsAffineHom A.D.G.X.hom := A.D.redG.isAffineHom
           WaldspurgerGroupBound U.F A.D.G
  boundH : letI : IsAffineHom A.D.H.X.hom := A.D.redH.isAffineHom
           WaldspurgerGroupBound U.F A.D.H
  pinning : A.D.HasPinning
  direction : HasFixedRegularDirection A.D.t A.D.α
  fibre : Nonempty (RegularDiagramFibre A.O (A.point j))
  coordinates : DiagramJordan.Coordinates A.D
  outside : ¬ IsCompactElement (A.point j) →
    ∀ n, ∃ B : AuxiliaryArgument.{e,a,b,d,t} P j n,
      Nonempty (AuxiliaryArgument.CentralLift.{a,b,e,d,t,h,0,l} B (A.point j))
  ramified : ∀ (Q : DiagramJordan A.D (A.point j)) (T : RegularDiagramFibre A.O (A.point j)),
    Q.RamifiedClass T (A.C.target_rational _) → Ramified.{v,w,e,k,a,b,d,s,t,m,o} A Q
  integral : ∀ (Q : DiagramJordan A.D (A.point j)) (V : IntegralRepresentative A.O Q),
    DiagramUnramified A.O V.J.ε → Nonempty (CompactCover.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N)

theorem cases_of_centralizer (hJ : DiagramJordanStatement) (hw : DiagramWeylLangStatement.{0})
    (hd : DiagramRemovalStatement.{0,o}) (he : DiagramExistenceStatement.{o})
    (hg : DiagramGeometricClassStatement.{0,o}) (hc : DiagramCompactnessStatement.{0,o,m,a})
    (hu : DiagramUnramifiedStatement.{0,o})
    (H : Centralizers.{v,w,e,k,a,b,d,s,t,u,z,r,m,o,h,l} A j N) :
    Nonempty (RegularGeometry.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N) ∨
      RamifiedSupport.{v,w,e,k,a,b,d,s,t} P j := by
  by_cases hj : IsCompactElement (A.point j)
  · obtain ⟨T⟩ := H.fibre
    have hr : A.Z.RationalH (A.point j) := A.C.target_rational _
    obtain ⟨⟨Q⟩, -⟩ := hJ A.Z (A.point j) hr hj T.endoscopic
    rcases Q.alternatives T hr H.boundH H.coordinates hw hd he hg H.pinning H.direction with hR | hV
    · have hQ := H.ramified Q T hR
      refine .inr ⟨?_, hQ.node⟩
      intro i b hi
      exact (A.C.removed Q hd hi).elim (hQ.main i b hi)
    · obtain ⟨V⟩ := hV
      obtain ⟨W⟩ := hu (D := A.D) H.boundG H.direction A.O V.J.ε V.unit V.J.torsion
        (V.J.rational_part V.rational)
      obtain ⟨C⟩ := H.integral Q V W
      exact .inl ⟨.compact C⟩
  · refine .inl ((A.C.geometric hd).excluded hc ?_ hj)
    intro n
    obtain ⟨B, ⟨L⟩⟩ := H.outside hj n
    exact ⟨B, ⟨L.projection⟩⟩

/-- The regular descent alternatives. The ramified case uses no Lie
identity, including when all main rows have empty support. -/
theorem cases_of_centralizer_laurent (hJ : DiagramJordanStatement) (hw : DiagramWeylLangStatement.{0})
    (he : DiagramExistenceStatement.{o}) (hgeo : DiagramGeometricClassStatement.{0,o})
    (hd : DiagramRemovalStatement.{0,o})
    (hc : DiagramCompactnessStatement.{0,o,m,a}) (hu : DiagramUnramifiedStatement.{0,o})
    (ht : ToralOrbitClosedStatement.{0}) (hr : CoverReductionStatement.{0})
    (hm : CoverTorusMeasuresStatement.{0})
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
    (h2 : 2 < ringChar 𝕜) (hg : WaldspurgerGood N (ringChar 𝕜))
    (hs : StandardLaurentInput.{r} 𝕜 N) (hn : PairedLaurentInput.{r} 𝕜 N)
    (hA : Centralizers.{v,w,e,k,a,b,d,s,t,u,z,r,m,o,h,l} A j N) :
    P.Excluded j ∨ P.Cancelled.{a,b,d,0,e,0,0,0,e,e,k,e} j ∨
      ∃ C : CompactRegular.{0,u,e,z,0,0,e,e,k,a,b,d,e,0} U (ringChar 𝕜) P,
        C.Descends j ∧ C.standard ∧ C.nonstandard := by
  rcases A.cases_of_centralizer hJ hw hd he hgeo hc hu hA with hG | ram
  · let G := Classical.choice hG
    exact G.cases_of_models ht hr hm h2 hg H
      (G.standard_of_laurent hs) (G.paired_of_laurent hn)
  · exact .inr (.inl (ram.cancelled ht hr hm))

end DiagramArgument

end Langlands.Endoscopy.Weighted.Unramified
