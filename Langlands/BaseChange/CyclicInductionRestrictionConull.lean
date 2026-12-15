import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.CyclicInductionTransfer

/-! # Haar conullity of regular restriction of scalars -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Set _root_.Topology Langlands.Analysis Langlands.JacquetLanglands
open private matrixResultant matrixResultant_map matrixResultant_ne_zero from
  Langlands.BaseChange.RegularLocusPolynomial

universe u v

private theorem restriction_polynomial {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    {d n m : ℕ} (a : Module.Basis (Fin d) F E)
    (b : Module.Basis (Fin m) F (Matrix (Fin n) (Fin n) E))
    (δ : GeneralLinear n E) (hδ : IsRegularSemisimple (restrictionEmbedding a n δ)) :
    ∃ p : MvPolynomial (Fin m) F, p ≠ 0 ∧ ∀ γ : GeneralLinear n E,
      IsRegularSemisimple (restrictionEmbedding a n γ) ↔
        MvPolynomial.eval (b.equivFun γ.val) p ≠ 0 := by
  let L := restrictionMatrixAlgHom a n
  let M : Matrix (Fin (n*d)) (Fin (n*d)) (MvPolynomial (Fin m) F) :=
    Matrix.of fun i j => ∑ t : Fin m, MvPolynomial.X t * MvPolynomial.C (L (b t) i j)
  have he (γ : GeneralLinear n E) :
      M.map (MvPolynomial.eval (b.equivFun γ.val)) = L γ.val := by
    have hsum : (∑ t, b.equivFun γ.val t • L (b t)) = L γ.val := by
      simpa only [map_sum, map_smul, Module.Basis.equivFun_apply] using congrArg L (b.sum_repr γ.val)
    refine Eq.trans ?_ hsum
    ext i j
    simp [M, Matrix.sum_apply]
  have hr (γ : GeneralLinear n E) : IsRegularSemisimple (restrictionEmbedding a n γ) ↔
      MvPolynomial.eval (b.equivFun γ.val) (matrixResultant M) ≠ 0 := by
    rw [← matrixResultant_map, he, matrixResultant_ne_zero]
    rfl
  refine ⟨matrixResultant M, ?_, hr⟩
  intro h
  exact (hr δ).mp hδ (by rw [h, map_zero])

/-- If some restriction is regular semisimple, almost every restriction is. -/
def CyclicInductionRestrictionConull : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] {d n : ℕ} (a : Module.Basis (Fin d) F E)
    (δ : GeneralLinear n E), IsRegularSemisimple (restrictionEmbedding a n δ) →
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ μ : Measure (GeneralLinear n E), μ.IsHaarMeasure →
      μ {γ | ¬ IsRegularSemisimple (restrictionEmbedding a n γ)} = 0

theorem cyclicInductionRestrictionConull : CyclicInductionRestrictionConull.{u, v} := by
  intro F _ _ _ _ E _ _ _ _ _ _ d n a δ₀ hδ₀
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := Langlands.LocalField.nhdsNE_zero_neBot F
  have : Infinite F := infinite_univ_iff.mp (infinite_of_mem_nhds (0 : F) Filter.univ_mem)
  have := generalLinear_locallyCompactSpace_of_finite F E n
  have := generalLinear_secondCountable_of_finiteAlgebra (F := F) (E := E) n
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro μ hμ
  let R := Matrix (Fin n) (Fin n) E
  have := finiteAlgebra_locallyCompactSpace F E
  have : SecondCountableTopology E := (finiteAlgebraCoordinates (F := F) (E := E)).secondCountableTopology
  have : LocallyCompactSpace R := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → E))
  have : SecondCountableTopology R := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → E))
  have : Module.Finite F R := inferInstanceAs (Module.Finite F (Fin n → Fin n → E))
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → E))
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace R := borel R
  have : BorelSpace R := ⟨rfl⟩
  let m := Module.finrank F R
  let b : Module.Basis (Fin m) F R := Module.finBasis F R
  let e : R ≃L[F] (Fin m → F) :=
    { toLinearEquiv := b.equivFun
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  obtain ⟨p, hp, hregular⟩ := restriction_polynomial a b δ₀ hδ₀
  let νF : Measure F := Measure.addHaar
  have : νF.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure F).IsAddHaarMeasure
  let νcoords : Measure (Fin m → F) := Measure.pi fun _ => νF
  have : νcoords.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let ν : Measure R := νcoords.map e.symm
  have : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map νcoords
  let Z : Set R := {M | MvPolynomial.eval (e M) p = 0}
  have hZ : MeasurableSet Z :=
    (isClosed_eq ((MvPolynomial.continuous_eval p).comp e.continuous) continuous_const).measurableSet
  have hν : ν Z = 0 := by
    change Measure.map e.symm νcoords Z = 0
    rw [Measure.map_apply e.symm.continuous.measurable hZ]
    have hpre : e.symm ⁻¹' Z = {x | MvPolynomial.eval x p = 0} := by
      ext x
      change MvPolynomial.eval (e (e.symm x)) p = 0 ↔ MvPolynomial.eval x p = 0
      rw [e.apply_symm_apply]
    rw [hpre]
    simpa only [not_not] using ae_iff.mp (ae_eval_ne_zero νF m p hp)
  have hZunits : {δ : GeneralLinear n E | ¬ IsRegularSemisimple (restrictionEmbedding a n δ)} =
      (Units.val : Rˣ → R) ⁻¹' Z := by
    ext δ
    change (¬ IsRegularSemisimple (restrictionEmbedding a n δ)) ↔ MvPolynomial.eval (b.equivFun (δ : R)) p = 0
    rw [hregular δ, not_not]
  rw [hZunits]
  exact measure_preimage_unitsVal_eq_zero ν μ
    (finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)).isOpen_range hZ hν

end Langlands.BaseChange
