import Langlands.Representation.CuspidalInduction.ReducedChart
import Langlands.Representation.CuspidalInduction.UnramifiedGenerators
import Langlands.Representation.CuspidalInduction.TorusFormula
import Langlands.Geometry.Building.KPUnramifiedApartmentLift

/-! Formula (2.1) is tested on each translated rational apartment.
For strict depth the comap is justified element by element, using that
the family over the maximal unramified field is decreasing. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.OrdinaryDepth
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.GaloisPointComparison
open CuspidalInduction.RootMotion.KP

theorem comap_conj {A H : Type*} [Group A] [Group H] (f : A →* H) (g : A) (B : Subgroup H) :
    (B.comap f).map (MulAut.conj g).toMonoidHom =
      (B.map (MulAut.conj (f g)).toMonoidHom).comap f := by
  apply MovesGroup.eq_map
  intro a
  rw [Subgroup.mem_comap,Subgroup.mem_comap,map_mul,map_mul,map_inv]
  exact MovesGroup.of_map (A := B) (g := f g) rfl (f a)

theorem comap_above {A H : Type*} [Group A] [Group H] (f : A →* H)
    {U : ℝ≥0 → Subgroup H} (h : Antitone U) (r : ℝ≥0) :
    (above U r).comap f = above (fun t => (U t).comap f) r := by
  have a : Antitone (fun t => (U t).comap f) := fun _ _ i => Subgroup.comap_mono (h i)
  ext b
  rw [Subgroup.mem_comap,mem_above h,mem_above a]
  rfl

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : KPBuildingDatum G}
local notation "K" => UnramifiedClosure F
local notation "ι" => rationalExtend F K G

local instance extendedAffine : IsAffineHom (baseChanged F K G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F K))
  infer_instance

variable (L : Filtration D.base) {t : D.base.UnramifiedComparisonTorus} (B : t.ApartmentLift)

theorem strict_descent (x : D.base.Apartment)
    (desc : ∀ r, (B.buildingData.moyPrasad B.centralizer_isTorus (B.e x) r).comap ι =
      L.Z.moyPrasad x r) (r : ℝ≥0) :
    (strictGroup B.buildingData B.centralizer_isTorus (B.e x) r).comap ι =
      L.Z.moyPrasadPlus x r := by
  rw [← strict_eq,comap_above ι (B.buildingData.moyPrasad_antitone B.centralizer_isTorus (B.e x)),
    funext desc]
  rfl

theorem rational_threshold (x : D.base.Apartment)
    (desc : ∀ r, (B.buildingData.moyPrasad B.centralizer_isTorus (B.e x) r).comap ι =
      L.Z.moyPrasad x r) (g : rationalPoints G) (r : ℝ≥0) :
    L.J (g • D.base.apartmentMap x) r =
      ((weakGroup B.buildingData B.centralizer_isTorus (B.e x) r).map
        (MulAut.conj (ι g)).toMonoidHom).comap ι ∧
    L.K (g • D.base.apartmentMap x) r =
      ((strictGroup B.buildingData B.centralizer_isTorus (B.e x) r).map
        (MulAut.conj (ι g)).toMonoidHom).comap ι := by
  obtain ⟨w,s⟩ := translated_levels L g x r
  rw [w,s,← desc,← weak_eq,← strict_descent L B x desc,comap_conj,comap_conj]
  exact ⟨rfl,rfl⟩

end CuspidalInduction.OrdinaryDepth
