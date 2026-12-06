import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair
import Langlands.Shimura.Unitary.HarrisUnitaryPointTopology
import Langlands.TraceFormula.RestrictedTensor.AdelicSplitting

/-! # The topology of the Harris unitary archimedean charts -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "U" => (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary

private local instance : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ _

private local instance realPointTopology :
    TopologicalSpace ((G₀).affinePoints (CommAlgCat.of ℚ ℝ)) :=
  (G₀).affinePointsTopologicalSpace (CommAlgCat.of ℚ ℝ)

private def unitaryRealChartContinuousEquiv : (D.rationalInvolution.baseChange ℝ).unitary ≃ₜ* U := by
  let : Fintype (E →+* ℝ) := Fintype.ofFinite _
  let : IsModuleTopology ℝ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) :=
    isModuleTopologyOfFiniteDimensional
  let : ContinuousAdd (ℝ ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd ℝ _
  let e := D.realMatrixEquiv C
  have hf : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  exact
    { toMulEquiv := D.unitaryRealChartEquiv C
      continuous_toFun := ((hf.units_map e.toMonoidHom).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((hb.units_map e.symm.toMonoidHom).comp continuous_subtype_val).subtype_mk _ }

/-- The chart over the real completion of `ℚ` as a topological group isomorphism. -/
def unitaryArchimedeanChartContinuousEquiv :
    PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace) ≃ₜ* U := by
  let u := AlgebraInvolution.SchemeModel.unitaryAffinePointsContinuousEquiv (S := ℝ)
    D.rationalBasis D.rationalInvolution
  let r := unitaryRealChartContinuousEquiv D C
  let a := AdelicWeilRestriction.realRatCompletion
  let f := CommAlgCat.ofHom a.symm.toAlgHom
  let b := CommAlgCat.ofHom a.toAlgHom
  have hf : Continuous ((G₀).affinePointMap f) := (G₀).continuous_affinePointMap f
    (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).continuous
  have hb : Continuous ((G₀).affinePointMap b) := (G₀).continuous_affinePointMap b
    AdelicWeilRestriction.continuous_realRatCompletion
  have hforward (x : PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace)) :
      D.unitaryArchimedeanChartEquiv C x = r (u ((G₀).affinePointMap f x)) :=
    congrArg (D.unitaryRealChartEquiv C) (D.unitaryArchimedeanPointsEquiv_eq x)
  have hback (y : U) : (D.unitaryArchimedeanChartEquiv C).symm y =
      (G₀).affinePointMap b (u.symm (r.symm y)) := by
    apply (D.unitaryArchimedeanChartEquiv C).injective
    rw [MulEquiv.apply_symm_apply]
    have hbf : b ≫ f = 𝟙 _ := by
      ext z
      exact a.symm_apply_apply z
    have hmaps : ((G₀).affinePointMap f).comp ((G₀).affinePointMap b) = MonoidHom.id _ := by
      rw [← GroupScheme.affinePointMap_comp, hbf, GroupScheme.affinePointMap_id]
    calc
      y = r (u (u.symm (r.symm y))) := by simp
      _ = r (u ((G₀).affinePointMap f ((G₀).affinePointMap b (u.symm (r.symm y))))) :=
        congrArg (fun z => r (u z)) (DFunLike.congr_fun hmaps (u.symm (r.symm y))).symm
      _ = _ := (hforward ((G₀).affinePointMap b (u.symm (r.symm y)))).symm
  exact
    { toMulEquiv := D.unitaryArchimedeanChartEquiv C
      continuous_toFun := (r.continuous.comp (u.continuous.comp hf)).congr (fun x => (hforward x).symm)
      continuous_invFun := (hb.comp (u.symm.continuous.comp r.symm.continuous)).congr
        (fun y => (hback y).symm) }

/-- The matrix chart on the infinite adelic point group over `ℚ`. -/
def unitaryInfiniteChartContinuousEquiv : InfiniteAdelicGroupPoints ℚ G₀ ≃ₜ* U := by
  let : Unique (Global.InfinitePlace ℚ) :=
    ⟨⟨Rat.infinitePlace⟩, fun _ => Subsingleton.elim _ _⟩
  let V := InfinitePlaceGroupPoints ℚ G₀
  let p : ((v : Global.InfinitePlace ℚ) → V v) ≃ₜ* V Rat.infinitePlace :=
    { toMulEquiv := MulEquiv.piUnique V
      continuous_toFun := continuous_apply Rat.infinitePlace
      continuous_invFun := (Homeomorph.piUnique V).symm.continuous }
  exact ((InfiniteAdelicGroupPoints.completions ℚ G₀).trans p).trans
    (unitaryArchimedeanChartContinuousEquiv D C)

/-- Inserting a charted real point via the infinite factor agrees with inserting
it at the unique archimedean place. -/
theorem ofInfinite_unitaryInfiniteChartContinuousEquiv_symm (x : U) :
    ofInfinite ℚ G₀ ((unitaryInfiniteChartContinuousEquiv D C).symm x) =
      D.unitaryArchimedeanAdelic C x := by
  let e := unitaryInfiniteChartContinuousEquiv D C
  change ofInfinite ℚ G₀ (e.symm x) =
    ofPlace ℚ G₀ (.inl Rat.infinitePlace) ((D.unitaryArchimedeanChartEquiv C).symm x)
  apply ext_atPlace
  rintro (v | v)
  · have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
    subst v
    rw [atPlace_ofPlace_same]
    change atInfinitePlace ℚ G₀ Rat.infinitePlace (ofInfinite ℚ G₀ (e.symm x)) = _
    rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofInfinite]
    apply (D.unitaryArchimedeanChartEquiv C).injective
    exact (e.apply_symm_apply x).trans ((D.unitaryArchimedeanChartEquiv C).apply_symm_apply x).symm
  · rw [atPlace_ofPlace_of_ne ℚ G₀ _ _ Sum.inr_ne_inl,
      Langlands.TraceFormula.RestrictedTensor.finitePlace_of_infinite]

end Langlands.Shimura.CentralSimpleUnitaryData
