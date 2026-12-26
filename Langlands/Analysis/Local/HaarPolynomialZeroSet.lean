import Langlands.Analysis.Local.PolynomialZeroSet
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.Algebra.Module.LinearMap.Polynomial

/-! # Null zero sets of polynomial functions for additive Haar measures -/

noncomputable section

namespace Langlands.Analysis

open MeasureTheory Filter

universe u v w

/-- On a finite-dimensional vector space over a nonarchimedean local field, with its module
topology and Borel σ-algebra, the zero set of a nonzero polynomial in the coordinates along a
basis is null for every additive Haar measure. -/
theorem ae_eval_repr_ne_zero {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    {ι : Type w} [Fintype ι] (b : Module.Basis ι F V) (p : MvPolynomial ι F) (hp : p ≠ 0)
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∀ᵐ v ∂μ, MvPolynomial.eval (b.repr v) p ≠ 0 := by
  classical
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have : T2Space V := HarmonicAnalysis.t2Space_of_finiteDimensional F V
  have : LocallyCompactSpace V := HarmonicAnalysis.locallyCompactSpace_of_finiteDimensional F V
  have : SecondCountableTopology V :=
    HarmonicAnalysis.secondCountableTopology_of_finiteDimensional F V
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd F V
  let n := Fintype.card ι
  let σ := Fintype.equivFin ι
  let q : MvPolynomial (Fin n) F := MvPolynomial.rename σ p
  have hq : q ≠ 0 := by
    intro h
    apply hp
    apply MvPolynomial.rename_injective σ σ.injective
    simpa [q] using h
  let φ : V ≃ₗ[F] (Fin n → F) := (b.reindex σ).equivFun
  have hφ (v : V) : MvPolynomial.eval (φ v) q = MvPolynomial.eval (b.repr v) p := by
    simp only [q, φ, MvPolynomial.eval_rename]
    congr 1
    exact congrArg _ (funext fun i => by simp)
  let e : V ≃ₜ+ (Fin n → F) :=
    { φ.toAddEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap φ.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap φ.symm.toLinearMap }
  have he (v : V) : e v = φ v := rfl
  have hes (t : Fin n → F) : e.symm t = φ.symm t := rfl
  have hopen : IsOpen {v : V | MvPolynomial.eval (b.repr v) p ≠ 0} := by
    have : {v : V | MvPolynomial.eval (b.repr v) p ≠ 0} =
        e ⁻¹' {t | MvPolynomial.eval t q ≠ 0} := by
      ext v
      simp [he, hφ]
    rw [this]
    exact (isOpen_ne_fun (MvPolynomial.continuous_eval q) continuous_const).preimage
      e.continuous
  let μF : Measure F := Measure.addHaar
  let ν := Measure.pi fun _ : Fin n => μF
  let μ' := ν.map e.symm
  have : μF.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure F).IsAddHaarMeasure
  have : ν.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : μ'.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  have hμ : μ ≪ μ' := by
    rw [Measure.isAddLeftInvariant_eq_smul μ μ']
    exact Measure.smul_absolutelyContinuous
  apply hμ.ae_le
  apply (ae_map_iff e.symm.continuous.measurable.aemeasurable hopen.measurableSet).2
  filter_upwards [Langlands.Analysis.ae_eval_ne_zero μF n q hq] with t ht
  change MvPolynomial.eval (b.repr (e.symm t)) p ≠ 0
  rw [← hφ, hes, φ.apply_symm_apply]
  exact ht

/-- A coefficient of the characteristic polynomial along a linear family of endomorphisms of a
finite free module, if it is nonzero at one point of a finite-dimensional space over a
nonarchimedean local field, is nonzero almost everywhere for every additive Haar measure. -/
theorem ae_charpoly_coeff_ne_zero {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    {M : Type w} [AddCommGroup M] [Module F M] [Module.Finite F M]
    (φ : V →ₗ[F] Module.End F M) (i : ℕ) (h : ∃ y, (φ y).charpoly.coeff i ≠ 0)
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∀ᵐ v ∂μ, (φ v).charpoly.coeff i ≠ 0 := by
  classical
  let b := Module.finBasis F V
  let P := (LinearMap.polyCharpoly φ b).coeff i
  have hP (v : V) : MvPolynomial.eval (b.repr v) P = (φ v).charpoly.coeff i :=
    LinearMap.polyCharpoly_coeff_eval φ b v i
  obtain ⟨y, hy⟩ := h
  have hP0 : P ≠ 0 := fun h0 => hy (by rw [← hP, h0, map_zero])
  filter_upwards [ae_eval_repr_ne_zero b P hP0 μ] with v hv
  rwa [← hP]

end Langlands.Analysis
