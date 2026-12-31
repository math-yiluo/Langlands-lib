import Langlands.Representation.CuspidalInduction.RationalThreshold

/-! The group formulas at all reduced points and in every compatible
special-torus lift of a rational apartment. This compares actual subgroups,
including at zero, before any coefficient field is introduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.OrdinaryDepth
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.GaloisPointComparison CuspidalInduction.RootMotion.KP
attribute [local instance] extendedAffine

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G)
local notation "K" => UnramifiedClosure F
local notation "ι" => rationalExtend F K G

def Definition24 (J S : P.ReducedBuilding → ℝ≥0 → Subgroup (rationalPoints G)) : Prop :=
  (∃ t : P.UnramifiedComparisonTorus, Nonempty t.ApartmentLift) ∧
  (∀ y : P.ReducedBuilding, ∃ g : rationalPoints G, ∃ x : P.Apartment, y = g • P.apartmentMap x) ∧
  (∀ y r a, a ∈ S y r ↔ ∃ s > r, a ∈ J y s) ∧
  ∀ (t : P.UnramifiedComparisonTorus) (B : t.ApartmentLift),
    TorusFormula F (B.buildingData.centralizerTorus B.centralizer_isTorus)
      B.centralizer_isTorus ∧
    (∀ x r, B.buildingData.moyPrasad B.centralizer_isTorus x r =
        weakGroup B.buildingData B.centralizer_isTorus x r ∧
      above (B.buildingData.moyPrasad B.centralizer_isTorus x) r =
        strictGroup B.buildingData B.centralizer_isTorus x r) ∧
    ∀ (g : rationalPoints G) (x : P.Apartment) (r : ℝ≥0),
      J (g • P.apartmentMap x) r =
        ((weakGroup B.buildingData B.centralizer_isTorus (B.e x) r).map
          (MulAut.conj (ι g)).toMonoidHom).comap ι ∧
      S (g • P.apartmentMap x) r =
        ((strictGroup B.buildingData B.centralizer_isTorus (B.e x) r).map
          (MulAut.conj (ι g)).toMonoidHom).comap ι

theorem definition24 {D : KPBuildingDatum G} (L : Filtration D.base)
    (ex : ∃ t : D.base.UnramifiedComparisonTorus, Nonempty t.ApartmentLift)
    (desc : ∀ (t : D.base.UnramifiedComparisonTorus) (B : t.ApartmentLift) x r,
      (B.buildingData.moyPrasad B.centralizer_isTorus (B.e x) r).comap ι =
        L.Z.moyPrasad x r) : Definition24 D.base L.J L.K := by
  refine ⟨ex,?_,L.mem,fun t B =>
    ⟨torus_formula F _ _,fun x r => ⟨weak_eq _ _ x r,strict_eq _ _ x r⟩,
      fun g x => rational_threshold L B x (desc t B x) g⟩⟩
  intro y
  obtain ⟨g,a,e⟩ := D.base.exists_smul_apartmentMap y
  exact ⟨g,a,e.symm⟩

end CuspidalInduction.OrdinaryDepth
