import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSection
import Langlands.Covering.KazhdanPatterson.KPJointSplitAbel
import Langlands.Covering.KazhdanPatterson.KPTraceLinearAction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints Langlands.TraceFormula
open Langlands.Global.RankinSelbergGlobal.UnramifiedWhittaker
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open Unramified Correspondence CompletionPadic
open scoped Classical NNReal
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open private normalize scalarSection positiveUnitRoot from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
local notation "A" => Adeles F
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
local notation "K" => jordanCompact F
local notation "L" => FiniteCompletion F v
local notation "G" => FiniteLocalGL F 2 v
local notation "H" => sphericalOpenSubgroup (padicField v) 1
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "δᵥ" => diagonalMatrixUnits (n := Fin 2) (FiniteCompletion F v)
local notation "U" => fun x : A => normOneShear F (Multiplicative.ofAdd x)

/-- Insert at a finite place and remove the split central component. -/
def splitPlaceHom : G →* (↥N) := (normalize hr : AdelicGL F 2 →* (↥N)).comp (sectionPlace v)

theorem splitPlaceHom_apply (x : G) : splitPlaceHom v x =
    ((kpTraceNormSplit hr).symm (adelicHomeomorph F 2 (kpLinearPlaceMap F 1 v x))).2 := by
  rw [kpLinearPlaceMap_adelic,ContinuousMulEquiv.apply_symm_apply]
  rfl

private theorem normalize_fixed (x : N) : normalize hr x.val = x := by
  apply Subtype.ext
  change (scalarSection (AdelicBlockDeterminantCharacter.determinantNorm F 2 x.val))⁻¹ * x.val = x.val
  rw [show AdelicBlockDeterminantCharacter.determinantNorm F 2 x.val = 1 from x.property,
    map_one,inv_one,one_mul]

/-- Conjugation by a standard compact element uses just its local component. -/
theorem splitPlaceHom_compact (k : K) :
    ∃ b : H, ∀ y : G, splitPlaceHom v (b.val * y * b.val⁻¹) =
      k.val⁻¹ * splitPlaceHom v y * k.val := by
  let m := AdelicGL.finite F 2 k.val.val
  let b := FiniteAdelicGL.localProjection F 2 v m
  have hb : b ∈ sphericalSubgroup (padicField v) 1 := by
    rw [← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v 1]
    exact (FiniteAdelicGL.mem_standardIntegral_iff_local F 2 m).mp k.property.2 v
  refine ⟨⟨b⁻¹,inv_mem hb⟩, fun y => ?_⟩
  have he : sectionPlace v (b⁻¹ * y * (b⁻¹)⁻¹) = k.val.val⁻¹ * sectionPlace v y * k.val.val := by
    have hs (x : G) : sectionPlace v x = AdelicGL.ofFinite F 2 (FiniteAdelicGL.localInclusion F 2 v x) := rfl
    apply AdelicGL.ext_infinite_finite F 2
    · simp only [hs,
        map_mul,map_inv,AdelicGL.infinite_ofFinite,inv_one,mul_one,inv_mul_cancel]
    · simp only [hs,
        map_mul,map_inv,AdelicGL.finite_ofFinite]
      apply FiniteAdelicGL.ext_localProjection F 2
      intro w
      by_cases hw : w = v
      · subst w
        simp only [map_mul,map_inv,FiniteAdelicGL.localProjection_localInclusion,inv_inv]
        rfl
      · simp only [map_mul,map_inv,FiniteAdelicGL.localProjection_localInclusion_of_ne F 2 v w hw,
          inv_one,mul_one,inv_mul_cancel]
  change normalize hr (sectionPlace v (b⁻¹ * y * (b⁻¹)⁻¹)) = _
  rw [he,map_mul,map_mul,map_inv,normalize_fixed]
  rfl

/-- An additive adele supported at the place of insertion. -/
def splitPlaceAdele (x : L) : A :=
  (0,RestrictedProduct.single (fun w : FinitePlace F => w.adicCompletionIntegers F) v x)

theorem splitPlaceHom_shear (x : L) :
    splitPlaceHom v (splitShear x) = (U) (splitPlaceAdele v x) := by
  have he : sectionPlace v (splitShear x) = splitShear (splitPlaceAdele v x) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact ofFinite_localInclusion_apply_diag F v _ (i := 0) rfl
    · exact ofFinite_localInclusion_apply_of_ne F v _ (i := 0) (j := 1) (by decide)
    · exact ofFinite_localInclusion_apply_zero F v _ (i := 1) (j := 0) (by decide) rfl
    · exact ofFinite_localInclusion_apply_diag F v _ (i := 1) rfl
  change normalize hr (sectionPlace v (splitShear x)) = _
  rw [he]
  exact normalize_fixed ((U) (splitPlaceAdele v x))

theorem sectionPlace_diagonal (d : Fin 2 → Lˣ) :
    sectionPlace v (δᵥ d) = δ (fun i => finiteIdeleInclusion F v (d i)) := by
  apply Units.ext
  rw [diagonalMatrixUnits_val]
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    change @Eq (NumberField.InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F)
      ((1 : Matrix (Fin 2) (Fin 2) (NumberField.InfiniteAdeleRing F)) i i,
        FiniteAdelicGL.localInclusion F 2 v (δᵥ d) i i) (1, _)
    refine Prod.ext (Matrix.one_apply_eq i) ?_
    apply IsDedekindDomain.FiniteAdeleRing.ext
    intro w
    change FiniteAdelicGL.localInclusion F 2 v (δᵥ d) i i w = Pi.mulSingle v (d i).val w
    by_cases hw : w = v
    · subst w
      rw [localInclusion_apply_self, Pi.mulSingle_eq_same,diagonalMatrixUnits_val,Matrix.diagonal_apply_eq]
    · rw [localInclusion_apply_of_ne F v w hw,Matrix.one_apply_eq,Pi.mulSingle_eq_of_ne hw]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact ofFinite_localInclusion_apply_zero F v (δᵥ d) hij (by rw [diagonalMatrixUnits_val,Matrix.diagonal_apply_ne _ hij])

/-- The diagonal and the two normalized idèles retain one common scalar factor. -/
theorem splitPlaceHom_diagonal (d : Fin 2 → Lˣ) :
    ∃ c : Ideles F, (splitPlaceHom v (δᵥ d)).val = δ (fun i => c * finiteIdeleInclusion F v (d i)) := by
  let t := AdelicBlockDeterminantCharacter.determinantNorm F 2 (sectionPlace v (δᵥ d))
  let c := PositiveRealIdeles.full F (positiveUnitRoot (Module.finrank ℚ F * 2) t)
  have he : (scalarSection t : AdelicGL F 2) = δ (fun _ => c) := Units.ext rfl
  refine ⟨c⁻¹,?_⟩
  change (scalarSection t : AdelicGL F 2)⁻¹ * sectionPlace v (δᵥ d) = _
  rw [he,sectionPlace_diagonal,← map_inv,← map_mul]
  rfl

/-- The diagonal element in determinant norm one defined by local entries. -/
def splitPlaceTorus (d : Fin 2 → Lˣ) : Z :=
  ⟨splitPlaceHom v (δᵥ d),by
    obtain ⟨c,h⟩ := splitPlaceHom_diagonal v d
    exact ⟨_,h.symm⟩⟩

end Langlands.KazhdanPatterson.RankTwoMoments
