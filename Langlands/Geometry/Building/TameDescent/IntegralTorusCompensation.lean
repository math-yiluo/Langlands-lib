import Langlands.Geometry.Building.IntegralModelSplitTorusApartment
import Langlands.BruhatTits.IntegralModels.FacetRootDatum
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.IntegralModel.ConnectedFibreDescent

/-! # Integral conjugation comparing a torus with its transported torus -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.BruhatTits.IntegralModels.IntegralTorusData

variable {R K : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
  {H : GroupScheme (Spec (CommRingCat.of K))}
  {D : RelativeComponentModelData R K H}
  {S : CommGroupScheme (Spec (CommRingCat.of K))} {i : S.toGrp ⟶ H}
  (T : IntegralTorusData D S i)

local notation "bκ" => IntegralModel.residueBaseMap R
local notation "bK" => Spec.algebraMap R K

/-- An automorphism of the neutral model can be followed by integral
conjugation so as to preserve its supplied maximal split torus. The same
integral torus automorphism induces the two fibre automorphisms. -/
def IntegralTorusCompensationStatement [IsAlgClosed (IsLocalRing.ResidueField R)] : Prop :=
  ∀ (σ : D.neutral.group ≅ D.neutral.group) (gam : H ≅ H),
    (GroupScheme.baseChange bK).map σ.hom ≫ D.neutral.genericIso.hom =
      D.neutral.genericIso.hom ≫ gam.hom →
    IsSplitTorus T.torus.toGrp → IsMaximalTorus T.specialFibreInclusion →
    ∃ (m : D.neutral.integralSections) (e : T.torus ≅ T.torus) (f : S ≅ S),
      (GroupScheme.baseChange bK).map (CommGroupScheme.groupHom e.hom) ≫ T.genericIso.hom =
          T.genericIso.hom ≫ CommGroupScheme.groupHom f.hom ∧
      i ≫ gam.hom ≫ (H.innerIso (D.neutral.integralPointMap m)).hom =
          CommGroupScheme.groupHom f.hom ≫ i ∧
      T.specialFibreInclusion ≫ (GroupScheme.baseChange bκ).map σ.hom ≫
          (D.neutral.specialFibre.innerIso (D.neutral.reduction m)).hom =
        CommGroupScheme.groupHom ((CommGroupScheme.baseChange bκ).map e.hom) ≫
          T.specialFibreInclusion

set_option maxHeartbeats 1650000 in
/-- Compare the two integral tori by Henselian conjugacy and transport
the resulting single equation to both fibres. -/
theorem integralTorusCompensation : T.IntegralTorusCompensationStatement := by
  intro σ gam hσ hT hTmax
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : IsAffine D.neutral.group.X.left := isAffine_of_isAffineHom D.neutral.group.X.hom
  have hconn : ConnectedSpace D.neutral.specialFibre.X.left :=
    D.neutral.hasConnectedSpecialFibre_of_hasConnectedFibres D.neutral_connectedFibres
  let : ConnectedSpace ((GroupScheme.baseChange
      (Spec.algebraMap R (IsLocalRing.ResidueField R))).obj D.neutral.group).X.left := hconn
  have hσmax : IsMaximalTorus
      (T := T.specialFibre) ((GroupScheme.baseChange bκ).map (T.inclusion ≫ σ.hom)) := by
    rw [CategoryTheory.Functor.map_comp]
    exact hTmax.comp_iso ((GroupScheme.baseChange bκ).mapIso σ)
  obtain ⟨m, e, he⟩ := exists_henselian_splitTorus_conjugacy
    (j₁ := T.inclusion ≫ σ.hom) (j₂ := T.inclusion)
    hT hT D.neutral_smooth (IsLocalRing.residue_surjective (R := R)) hσmax hTmax
  let eT : (CommGroupScheme.baseChange bK).obj T.torus ≅ S :=
    CommGroupScheme.isoOfGroupIso T.genericIso
  let f := eT.symm ≪≫ (CommGroupScheme.baseChange bK).mapIso e ≪≫ eT
  have hf : (GroupScheme.baseChange bK).map (CommGroupScheme.groupHom e.hom) ≫ T.genericIso.hom =
      T.genericIso.hom ≫ CommGroupScheme.groupHom f.hom := by
    change (GroupScheme.baseChange bK).map (CommGroupScheme.groupHom e.hom) ≫ T.genericIso.hom =
      T.genericIso.hom ≫ T.genericIso.inv ≫
        (GroupScheme.baseChange bK).map (CommGroupScheme.groupHom e.hom) ≫ T.genericIso.hom
    rw [Iso.hom_inv_id_assoc]
  refine ⟨m, e, f, hf, ?_, ?_⟩
  · have h₁ : D.neutral.genericTorusMap T.torus (T.inclusion ≫ σ.hom) =
        T.genericIso.hom ≫ i ≫ gam.hom := by
      unfold IntegralModel.genericTorusMap
      rw [CategoryTheory.Functor.map_comp, Category.assoc, hσ, ← Category.assoc, T.generic_comm,
        Category.assoc]
    have h₂ : D.neutral.genericTorusMap T.torus T.inclusion = T.genericIso.hom ≫ i :=
      T.generic_comm
    let eK := (GroupScheme.baseChange bK).map (CommGroupScheme.groupHom e.hom)
    let g := (H.innerIso (D.neutral.integralPointMap m)).hom
    apply (cancel_epi T.genericIso.hom).mp
    calc
      T.genericIso.hom ≫ i ≫ gam.hom ≫ g =
          D.neutral.genericTorusMap T.torus (T.inclusion ≫ σ.hom) ≫ g := by
        rw [h₁]
        simp only [Category.assoc]
      _ = eK ≫ D.neutral.genericTorusMap T.torus T.inclusion :=
        D.neutral.genericTorusMap_conjugation m e he
      _ = T.genericIso.hom ≫ CommGroupScheme.groupHom f.hom ≫ i := by
        rw [h₂, ← Category.assoc, show eK ≫ T.genericIso.hom = _ from hf, Category.assoc]
  · have h := congrArg (fun q => (GroupScheme.baseChange bκ).map q) he
    simp only [CategoryTheory.Functor.map_comp, baseChange_innerIso_hom] at h
    exact h

end Langlands.BruhatTits.IntegralModels.IntegralTorusData
