import Langlands.Representation.CuspidalInduction.Simultaneous
import Langlands.Geometry.Building.GroupAxiomsExistenceStatement

/-! Compact induction over arbitrary coefficient fields of characteristic different from the residue characteristic. The group and coefficient fields can live
in different universes. All covers and coefficients share the same
reduced building, depth families, and depth-zero reductions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Covering.KaplanSzpruch Langlands.BruhatTits.SpecialCompact Cover
open RootMotion RootMotion.Actual
attribute [local instance] affineSource pointTopology OrdinaryDepth.extendedAffine
universe k u v w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

def CompactInductionStatement (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G) : Prop :=
  letI := hG.isAffineHom
  letI : Smooth G.X.hom := hG.smooth
  letI : T2Space F := BruhatTits.localField_t2Space F
  letI : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  ∃ D : KPBuildingDatum G, D.SatisfiesGroupAxioms ∧
    ∃ h : ChartData D.base,
      OrdinaryDepth.Definition24 D.base (weak h) (strict h) ∧
      (∀ x, ∃ (M : GroupScheme (Spec (CommRingCat.of 𝓀[F])))
        (red : weak h x 0 →* rationalPoints M), ReductiveReduction h red) ∧
      (∀ (κ : Type k) [Field κ], ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0 →
        FieldTheorems.{k,u,v,w,z} κ D.base (weak h) (strict h) ∧
        NamedOrbits.{k,u,v,w,z} h κ)

/-- The common input from the two character-filtration
theorems. This only speaks about the building and its groups. -/
def CharacterGroups {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (D : KPBuildingDatum G) : Prop :=
  ∃ L : KP.Filtration D.base, L.Z.SatisfiesFiltrationAxioms ∧
    L.Z.IsDoubleRootCommutatorFriendly ∧ L.Z.IsOpenFiltration ∧
    PointModels D.base L.J L.K ∧
    (∃ t : D.base.UnramifiedComparisonTorus, Nonempty t.ApartmentLift) ∧
    ∀ (t : D.base.UnramifiedComparisonTorus) (B : t.ApartmentLift) x r,
      (B.buildingData.moyPrasad B.centralizer_isTorus (B.e x) r).comap
        (GaloisPointComparison.rationalExtend F (UnramifiedClosure F) G) = L.Z.moyPrasad x r

theorem assemble (existence : GroupAxiomsExistenceStatement.{u})
    (pr : PrasadRationalStatement.{u})
    (joint : JointSpecialCompactBasisExistenceStatement.{u})
    (ks0 : LocalSplittingsStatement.{u,u}) (ks : LocalSplittingsStatement.{u,v})
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (characterGroups : letI := hG.isAffineHom
      ∀ D : KPBuildingDatum G, D.SatisfiesGroupAxioms → CharacterGroups D) :
    CompactInductionStatement.{k,u,v,w,z} G hG := by
  let _ := hG.isAffineHom
  let _ : Smooth G.X.hom := hG.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨D,d⟩ := existence F G hG
  obtain ⟨L,fil,double,op,models,ex,desc⟩ := characterGroups D d
  let h := KP.reducedChart d pr L fil double op
  refine ⟨D,d,h,OrdinaryDepth.definition24 L ex desc,reductions h d pr models,?_⟩
  intro κ _ hp
  exact ⟨field_theorems h (pro_of_models h models) joint ks0 ks hp,
    named_orbits h models joint ks0 ks hp⟩

end CuspidalInduction
