import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.BaseChange.Unitary.SimilitudeGramNormCoordinates
import Langlands.Algebra.UnitConjugacyDescent
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints

/-! # Algebra conjugators for stably conjugate similitudes -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open Langlands.CentralSimple Langlands.GroupScheme Langlands.Shimura Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
  {d : ℕ} (b : Module.Basis (Fin d) k B) (s : AlgebraInvolution k B)

section ScalarTower

variable {F E : Type} [CommRing F] [CommRing E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

def gramCancelBaseChangeAlg : E ⊗[F] (F ⊗[k] B) ≃ₐ[F] E ⊗[k] B :=
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange k F F E B
  (AlgEquiv.ofLinearEquiv e.symm
    (by simp [e, Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ ↦ by
      simp [e, Algebra.TensorProduct.tmul_mul_tmul]))).symm

theorem gramCancelBaseChange_extendUnit
    (u : (F ⊗[k] B)ˣ) :
    Units.map (gramCancelBaseChangeAlg (E := E) (B := B)).toMonoidHom
        (extendUnit E u) =
      Units.map (AlgebraInvolution.changeCoefficients (A := B)
        ((Algebra.ofId F E).restrictScalars k)).toMonoidHom u := by
  apply Units.ext
  change TensorProduct.AlgebraTensorModule.cancelBaseChange k F F E B
      (1 ⊗ₜ[F] (u : F ⊗[k] B)) =
    AlgebraInvolution.changeCoefficients (A := B)
      ((Algebra.ofId F E).restrictScalars k) (u : F ⊗[k] B)
  generalize (u : F ⊗[k] B) = a
  induction a using TensorProduct.inductionOn with
  | tmul f z =>
    simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
      AlgebraInvolution.changeCoefficients_tmul, Algebra.smul_def, mul_one]
    rfl
  | add a a' ha ha' => simp [TensorProduct.tmul_add, ha, ha']

end ScalarTower

section FieldCoefficients

open AlgebraInvolution.SchemeModel

variable {F E : Type} [Field F] [Infinite F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

/-- Conjugacy of extended points implies equality of the original multipliers
and conjugacy of the original underlying algebra units. -/
theorem ordinaryCoordinates_of_affinePointMap_conjugate
    {x y : (globalSimilitudeGroup b s).affinePoints (CommAlgCat.of k F)}
    (h : IsTwistedConjugate ⊤ (MonoidHom.id _)
      ((globalSimilitudeGroup b s).affinePointMap
        (CommAlgCat.ofHom ((Algebra.ofId F E).restrictScalars k)) x)
      ((globalSimilitudeGroup b s).affinePointMap
        (CommAlgCat.ofHom ((Algebra.ofId F E).restrictScalars k)) y)) :
    (s.baseChange F).multiplier (affinePointsEquiv b s (CommAlgCat.of k F) x) =
      (s.baseChange F).multiplier (affinePointsEquiv b s (CommAlgCat.of k F) y) ∧
    IsConj
      ((s.baseChange F).underlyingUnit (affinePointsEquiv b s (CommAlgCat.of k F) x))
      ((s.baseChange F).underlyingUnit (affinePointsEquiv b s (CommAlgCat.of k F) y)) := by
  let a := CommAlgCat.ofHom ((Algebra.ofId F E).restrictScalars k)
  let eF := affinePointsEquiv b s (CommAlgCat.of k F)
  let eE := affinePointsEquiv b s (CommAlgCat.of k E)
  have hmap (z : (globalSimilitudeGroup b s).affinePoints (CommAlgCat.of k F)) :
      eE ((globalSimilitudeGroup b s).affinePointMap a z) = s.baseChangeMap a (eF z) :=
    affinePointsEquiv_naturality b s a z
  obtain ⟨w, -, hw⟩ := h
  change w⁻¹ * (globalSimilitudeGroup b s).affinePointMap a x * w =
    (globalSimilitudeGroup b s).affinePointMap a y at hw
  have hE := congrArg eE hw
  simp only [map_mul, map_inv, hmap] at hE
  change (s.baseChange F).multiplier (eF x) = (s.baseChange F).multiplier (eF y) ∧
    IsConj ((s.baseChange F).underlyingUnit (eF x)) ((s.baseChange F).underlyingUnit (eF y))
  constructor
  · have hc := congrArg (s.baseChange E).multiplier hE
    simp only [map_mul, map_inv] at hc
    rw [mul_comm _ ((s.baseChange E).multiplier (eE w)), ← mul_assoc, mul_inv_cancel, one_mul] at hc
    exact Units.map_injective (algebraMap F E).injective hc
  · let : FiniteDimensional F (F ⊗[k] B) := Module.Finite.of_basis (b.baseChange F)
    let e := Units.mapEquiv
      (gramCancelBaseChangeAlg (k := k) (F := F) (E := E) (B := B)).toRingEquiv.toMulEquiv
    have he (z : (s.baseChange F).similitudes) :
        e (extendUnit E ((s.baseChange F).underlyingUnit z)) =
          (s.baseChange E).underlyingUnit (s.baseChangeMap a z) :=
      gramCancelBaseChange_extendUnit ((s.baseChange F).underlyingUnit z)
    have hu := congrArg (s.baseChange E).underlyingUnit hE
    simp only [map_mul, map_inv, ← he] at hu
    apply Langlands.isConj_of_isConj_tensorProduct (k := F) (L := E)
    refine isConj_iff.mpr ⟨(e.symm ((s.baseChange E).underlyingUnit (eE w)))⁻¹, e.injective ?_⟩
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, inv_inv]
    exact hu

/-- Geometric conjugacy over a field gives concrete multiplier equality and
conjugacy in the underlying algebra over that field. -/
theorem ordinaryCoordinates_of_stablyConjugate
    {x y : (globalSimilitudeGroup b s).affinePoints (CommAlgCat.of k F)}
    (h : SimilitudeStablyConjugate x y) :
    (s.baseChange F).multiplier (affinePointsEquiv b s (CommAlgCat.of k F) x) =
      (s.baseChange F).multiplier (affinePointsEquiv b s (CommAlgCat.of k F) y) ∧
    IsConj
      ((s.baseChange F).underlyingUnit (affinePointsEquiv b s (CommAlgCat.of k F) x))
      ((s.baseChange F).underlyingUnit (affinePointsEquiv b s (CommAlgCat.of k F) y)) :=
  ordinaryCoordinates_of_affinePointMap_conjugate b s (E := AlgebraicClosure F) h

/-- Stable conjugacy after a further field extension still gives ordinary
coordinates over the original test field. -/
theorem ordinaryCoordinates_of_stablyConjugate_affinePointMap
    {x y : (globalSimilitudeGroup b s).affinePoints (CommAlgCat.of k F)}
    (h : SimilitudeStablyConjugate
      ((globalSimilitudeGroup b s).affinePointMap
        (CommAlgCat.ofHom ((Algebra.ofId F E).restrictScalars k)) x)
      ((globalSimilitudeGroup b s).affinePointMap
        (CommAlgCat.ofHom ((Algebra.ofId F E).restrictScalars k)) y)) :
    (s.baseChange F).multiplier (affinePointsEquiv b s (CommAlgCat.of k F) x) =
      (s.baseChange F).multiplier (affinePointsEquiv b s (CommAlgCat.of k F) y) ∧
    IsConj
      ((s.baseChange F).underlyingUnit (affinePointsEquiv b s (CommAlgCat.of k F) x))
      ((s.baseChange F).underlyingUnit (affinePointsEquiv b s (CommAlgCat.of k F) y)) := by
  let a := CommAlgCat.ofHom ((Algebra.ofId F E).restrictScalars k)
  let c := CommAlgCat.ofHom ((Algebra.ofId E (AlgebraicClosure E)).restrictScalars k)
  let t := CommAlgCat.ofHom ((Algebra.ofId F (AlgebraicClosure E)).restrictScalars k)
  have hcomp : a ≫ c = t := by
    change CommAlgCat.ofHom (c.hom.comp a.hom) = CommAlgCat.ofHom t.hom
    congr 1
  change IsTwistedConjugate ⊤ (MonoidHom.id _)
    (((globalSimilitudeGroup b s).affinePointMap c).comp
        ((globalSimilitudeGroup b s).affinePointMap a) x)
    (((globalSimilitudeGroup b s).affinePointMap c).comp
        ((globalSimilitudeGroup b s).affinePointMap a) y) at h
  rw [← GroupScheme.affinePointMap_comp, hcomp] at h
  exact ordinaryCoordinates_of_affinePointMap_conjugate b s (E := AlgebraicClosure E) h

/-- Stably conjugate points over an infinite field are related by the Gram
construction on an algebra unit. -/
theorem exists_ordinaryGramConjugator_of_stablyConjugate
    {x y : (globalSimilitudeGroup b s).affinePoints (CommAlgCat.of k F)}
    (h : SimilitudeStablyConjugate x y) :
    ∃ (w : (F ⊗[k] B)ˣ) (hw : Commute ((s.baseChange F).leftGram w)
        ((s.baseChange F).underlyingUnit (affinePointsEquiv b s (CommAlgCat.of k F) x))),
      (s.baseChange F).conjugateByWithGram (affinePointsEquiv b s (CommAlgCat.of k F) x) w hw =
        affinePointsEquiv b s (CommAlgCat.of k F) y := by
  obtain ⟨hc, hconj⟩ := ordinaryCoordinates_of_stablyConjugate b s h
  obtain ⟨w, hw⟩ := isConj_iff.mp hconj
  refine ⟨w⁻¹, SimilitudeTorus.exists_gram_conjugate (s.baseChange F) ?_ hc.symm⟩
  simpa only [inv_inv] using hw

end FieldCoefficients

section RationalCoordinates

open AlgebraInvolution.SchemeModel

variable [NumberField k]

/-- Stable conjugacy of two principal points at a finite place gives an
ordinary Gram conjugator over the number field. -/
theorem exists_rationalGramConjugator_of_stablyConjugate_atFinitePlace
    (v : FinitePlace k) {x y : RationalGroupPoints k (globalSimilitudeGroup b s)}
    (h : SimilitudeStablyConjugate
      (atPlace k (globalSimilitudeGroup b s) (.inr v) (rational k _ x))
      (atPlace k (globalSimilitudeGroup b s) (.inr v) (rational k _ y))) :
    ∃ (w : Bˣ) (hw : Commute (s.leftGram w)
        (s.underlyingUnit (s.basePointsEquiv.symm
          (affinePointsEquiv b s (CommAlgCat.of k k) x)))),
      s.conjugateByWithGram
        (s.basePointsEquiv.symm (affinePointsEquiv b s (CommAlgCat.of k k) x)) w hw =
        s.basePointsEquiv.symm (affinePointsEquiv b s (CommAlgCat.of k k) y) := by
  let G := globalSimilitudeGroup b s
  let F := FiniteCompletion k v
  let a := CommAlgCat.ofHom ((Algebra.ofId k F).restrictScalars k)
  have hloc (z : RationalGroupPoints k G) :
      atPlace k G (.inr v) (rational k G z) = G.affinePointMap a z := by
    change ((G.affinePointMap (CommAlgCat.ofHom (adeleProjection k (.inr v)))).comp
      (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k (Adeles k))))) z = _
    rw [← GroupScheme.affinePointMap_comp]
    congr 2
  rw [hloc, hloc] at h
  obtain ⟨hc, hconj⟩ :=
    ordinaryCoordinates_of_stablyConjugate_affinePointMap b s (F := k) (E := F) h
  obtain ⟨w, hw⟩ := isConj_iff.mp hconj
  let f := Units.map (Algebra.TensorProduct.lid k B).toRingHom.toMonoidHom
  have hf (p : (s.baseChange k).similitudes) :
      f ((s.baseChange k).underlyingUnit p) = s.underlyingUnit (s.basePointsEquiv.symm p) :=
    rfl
  have hw' := congrArg f hw
  simp only [map_mul, map_inv, hf] at hw'
  refine ⟨(f w)⁻¹, SimilitudeTorus.exists_gram_conjugate s ?_ hc.symm⟩
  simpa only [inv_inv] using hw'

end RationalCoordinates
end Langlands.BaseChange.Unitary
