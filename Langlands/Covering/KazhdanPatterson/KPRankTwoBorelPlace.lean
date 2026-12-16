import Langlands.Covering.KazhdanPatterson.KPRankTwoDiagonalLevi
import Langlands.Covering.KazhdanPatterson.KPLinearSphericalVector
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSection
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 95000
set_option synthInstance.maxHeartbeats 70000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.RankinSelbergGlobal.UnramifiedWhittaker Langlands.GeneralLinear.BlockShape
  Langlands.Correspondence Langlands.Unramified Langlands.Conductor.UnramifiedPrincipalSeries
  CompletionPadic


variable {F : Type} [Field F] [NumberField F] (v : Langlands.Global.FinitePlace F)
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
local notation "u" => StandardParabolicFamily.iU (family F 2) J
local notation "H" => AdelicGroupPoints F G
local notation "eGL" => adelicHomeomorph F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _

/-- The two diagonal entries of a local upper triangular matrix, inserted as idèles. -/
def borelIdeles (b : Borel (F := (padicField v).Carrier) 1) : Fin 2 → Ideles F :=
  fun i => finiteIdeleInclusion F v (diagonalUnit 1 i b)

private theorem place_diagonal (b : Borel (F := (padicField v).Carrier) 1) (i : Fin 2) :
    (sectionPlace v b.val).val i i = (borelIdeles v b i : Adeles F) := by
  classical
  change @Eq (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
    ((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing F)) i i,
      FiniteAdelicGL.localInclusion F 2 v b.val i i) (1, _)
  refine Prod.ext (Matrix.one_apply_eq i) ?_
  apply IsDedekindDomain.FiniteAdeleRing.ext
  intro w
  change FiniteAdelicGL.localInclusion F 2 v b.val i i w = Pi.mulSingle v (b.val i i) w
  by_cases hw : w = v
  · subst w
    rw [localInclusion_apply_self, Pi.mulSingle_eq_same]
  · rw [localInclusion_apply_of_ne F v w hw, Matrix.one_apply_eq, Pi.mulSingle_eq_of_ne hw]

private theorem diagonal_inverse (z : Fin 2 → Ideles F) :
    ((eGL) (map F P G p (map F M P l (diagonalLevi F z)))⁻¹).val =
      Matrix.diagonal fun i => ((z i)⁻¹ : (Adeles F)ˣ).val := by
  rw [← map_inv, ← map_inv, ← map_inv]
  exact diagonalLevi_matrix F (z⁻¹)

/-- A local Borel point factors through the adelic unipotent image and the standard Levi. -/
theorem borelPlace_factor (b : Borel (F := (padicField v).Carrier) 1) :
    ∃ a ∈ parabolicUnipotentImage F p u, kpLinearPlaceMap F 1 v b.val =
      a * map F P G p (map F M P l (diagonalLevi F (borelIdeles v b))) := by
  let d := map F P G p (map F M P l (diagonalLevi F (borelIdeles v b)))
  let x := kpLinearPlaceMap F 1 v b.val
  refine ⟨x * d⁻¹, ?_, (inv_mul_cancel_right x d).symm⟩
  apply (mem_adelicPoints_unipotent_blockIndex_iff B _).mpr
  rw [singletons_unipotentSubgroup]
  have hx : (eGL) x = sectionPlace v b.val := by
    rw [show x = _ from kpLinearPlaceMap_adelic v b.val, ContinuousMulEquiv.apply_symm_apply]
    rfl
  have hm : ((eGL) (x * d⁻¹)).val = (sectionPlace v b.val).val *
      Matrix.diagonal (fun i => ((borelIdeles v b i)⁻¹ : (Adeles F)ˣ).val) := by
    rw [map_mul, hx, Units.val_mul, diagonal_inverse]
  change ((eGL) (x * d⁻¹)).val.IsUpperTriangular ∧ ∀ i, ((eGL) (x * d⁻¹)).val i i = 1
  rw [hm]
  constructor
  · intro i j hji
    rw [Matrix.mul_diagonal, show (sectionPlace v b.val).val i j = 0 from
      ofFinite_localInclusion_apply_zero F v _ (ne_of_gt hji) (b.property hji), zero_mul]
  · intro i
    rw [Matrix.mul_diagonal, place_diagonal, Units.mul_inv]

end Langlands.KazhdanPatterson.RankTwoMoments
