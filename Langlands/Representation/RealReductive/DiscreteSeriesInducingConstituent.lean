import Langlands.Representation.RealReductive.Bridge.HarishChandraOrthogonalSum
import Langlands.Representation.RealReductive.InductionOrthogonalSum
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice
import Langlands.Representation.RealReductive.RightRegularSquareIntegrability
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.Vogan.PrincipalSeries
import Langlands.Representation.RealReductive.ZeroLeviCuspidality

/-! # A discrete-series inducing constituent of a finite regular model -/

set_option autoImplicit false

noncomputable section

open ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace

namespace Langlands.RealReductive

universe u v w w'

private theorem exists_isometricIntertwiner {G : Type v} [Group G] [TopologicalSpace G]
    {π : HilbertRepresentation.{v, w} G} {τ : HilbertRepresentation.{v, w'} G}
    (hπ : π.IsUnitary) (hτ : τ.IsUnitary) (hirr : π.IsIrreducible)
    (T : π.Space →L[ℂ] τ.Space) (hT : T ≠ 0)
    (hcomm : ∀ g x, T (π.action g x) = τ.action g (T x)) :
    ∃ e : π.Space →ₗᵢ[ℂ] τ.Space, ∀ g x, e (π.action g x) = τ.action g (e x) := by
  have hinv (g : G) (x : π.Space) : π.action g (π.action g⁻¹ x) = x := by
    change (π.action g * π.action g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hadj (g : G) (y : τ.Space) : T.adjoint (τ.action g y) = π.action g (T.adjoint y) := by
    apply ext_inner_right ℂ
    intro x
    calc
      _ = ⟪τ.action g y, τ.action g (T (π.action g⁻¹ x))⟫_ℂ := by
        rw [adjoint_inner_left, ← hcomm, hinv]
      _ = ⟪y, T (π.action g⁻¹ x)⟫_ℂ := hτ _ _ _
      _ = _ := by rw [← adjoint_inner_left, ← hπ g (T.adjoint y), hinv]
  have hA (g : G) : Commute (T.adjoint.comp T) (π.action g) := by
    apply ContinuousLinearMap.ext
    intro x
    change T.adjoint (T (π.action g x)) = π.action g (T.adjoint (T x))
    rw [hcomm, hadj]
  obtain ⟨c, hc⟩ := Archimedean.exists_eq_scalar_of_unitary_commute π.action hπ hirr _ hA
  have hnorm (x : π.Space) : ‖T x‖ ^ 2 = c.re * ‖x‖ ^ 2 := by
    have hTx : T.adjoint (T x) = c • x := congrArg (fun A : π.Space →L[ℂ] π.Space => A x) hc
    have hi : ⟪T x, T x⟫_ℂ = c * ⟪x, x⟫_ℂ := by
      rw [← adjoint_inner_right, hTx, inner_smul_right]
    have hr := congrArg Complex.re hi
    rw [Complex.mul_re, ← RCLike.im_eq_complex_im, inner_self_im (𝕜 := ℂ) x, mul_zero,
      sub_zero] at hr
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact hr
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hT (ContinuousLinearMap.ext h)
  have hcpos : 0 < c.re := pos_of_mul_pos_left
    (hnorm x ▸ sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg ‖x‖)
  let r := Real.sqrt c.re
  have hr : 0 < r := Real.sqrt_pos.2 hcpos
  have hTnorm (x : π.Space) : ‖T x‖ = r * ‖x‖ := by
    nlinarith [hnorm x, Real.sq_sqrt hcpos.le, mul_pow r ‖x‖ 2,
      mul_nonneg hr.le (norm_nonneg x), norm_nonneg (T x)]
  let e : π.Space →ₗᵢ[ℂ] τ.Space :=
    ⟨(r⁻¹ : ℂ) • T.toLinearMap, fun x => by
      change ‖(r : ℂ)⁻¹ • T x‖ = ‖x‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, hTnorm,
        ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]⟩
  refine ⟨e, fun g x => ?_⟩
  change (r : ℂ)⁻¹ • T (π.action g x) = τ.action g ((r : ℂ)⁻¹ • T x)
  rw [hcomm, map_smul]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem zeroLevi_discreteSeries_of_rightRegular
    [SecondCountableTopology P.zeroLeviSubgroup]
    [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
    (μ : Measure P.zeroLeviSubgroup) [μ.IsHaarMeasure] [SFinite μ]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (hu : δ.IsUnitary) (hi : δ.IsIrreducible)
    (T : δ.Space →L[ℂ] Lp ℂ 2 μ) (hT : T ≠ 0)
    (hcomm : ∀ g x, T (δ.action g x) = Langlands.Analysis.compactRightRegular μ g (T x)) :
    P.zeroLevi.IsIrreducibleDiscreteSeries δ := by
  let _ : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let _ : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  let e := P.zeroLeviZeroGroupEquiv.symm
  refine ⟨hi, P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary δ hi hu, inferInstance,
    inferInstance, μ.map e, e.isHaarMeasure_map μ, ?_⟩
  refine ⟨fun g x y => hu (g : P.zeroLeviSubgroup) x y, fun x _ y _ => ?_⟩
  have hlp := rightRegularSquareIntegrability μ δ T hi hu hT hcomm x y
  exact e.toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff.mpr hlp

/-- An irreducible unitary representation embedded in induction from a finite
orthogonal sum in the right regular representation of the zero Levi embeds in
induction from one of its discrete-series summands. -/
def DiscreteSeriesInducingConstituentStatement : Prop :=
  R.IsInnerType → P.zeroLevi.IsInnerType →
  (∀ [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup],
    DiscreteSeriesExistenceStatement.{u, v, w} P.zeroLevi) →
  ∀ [SecondCountableTopology P.zeroLeviSubgroup]
    [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
    (μ : Measure P.zeroLeviSubgroup) [μ.IsHaarMeasure] [SFinite μ]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant],
    ∀ (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup), σ.IsUnitary →
      ∀ J : σ.Space →ₗᵢ[ℂ] Lp ℂ 2 μ,
        (∀ g x, J (σ.action g x) = Langlands.Analysis.compactRightRegular μ g (J x)) →
        ∀ {n : ℕ} (pieces : Fin n → HilbertRepresentation.{v, w} P.zeroLeviSubgroup),
          σ.IsOrthogonalSumOf pieces →
          ∀ (ν : P.ComplexDual), (∀ H : P.splitPart, (ν H).re = 0) →
            ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary →
              (∃ e : π.Space →ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space,
                ∀ g x, e (π.action g x) = (P.normalizedInduction σ ν).action g (e x)) →
              ∃ i : Fin n, P.IsCuspidal ∧ P.zeroLevi.IsIrreducibleDiscreteSeries (pieces i) ∧
                (pieces i).IsUnitary ∧
                ∃ e : π.Space →ₗᵢ[ℂ] (P.normalizedInduction (pieces i) ν).Space,
                  ∀ g x, e (π.action g x) = (P.normalizedInduction (pieces i) ν).action g (e x)

set_option maxHeartbeats 600000 in
theorem discreteSeriesInducingConstituent : DiscreteSeriesInducingConstituentStatement.{u, v, w} P := by
  classical
  intro hR hM hExist _ _ _ μ _ _ _ _ σ huσ J hJ n pieces hpieces ν hν π hπ huπ ⟨e, he⟩
  obtain ⟨j, hj, horth, hsum⟩ := hpieces
  have hu (i : Fin n) : (pieces i).IsUnitary := by
    intro g x y
    rw [← (j i).inner_map_map, (hj i).2, (hj i).2, huσ, (j i).inner_map_map]
  obtain ⟨I, hI, hOrth, hSum⟩ :=
    P.normalizedInduction_orthogonalSum ν pieces j (fun i => (hj i).2) horth hsum
  have hspan : (⨆ i, LinearMap.range (I i).toLinearMap) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := hSum x
    exact Submodule.sum_mem _ fun i _ =>
      (le_iSup (fun i => LinearMap.range (I i).toLinearMap) i) ⟨y i, rfl⟩
  let T (i : Fin n) := (orthogonalComponent I i).comp e.toContinuousLinearMap
  obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by
    by_contra! h
    let _ := hπ.1
    obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
    have hc (i : Fin n) : orthogonalComponent I i (e x) = 0 :=
      congrArg (fun A => A x) (h i)
    have hy := sum_orthogonalComponent I hOrth hspan (e x)
    simp only [hc, map_zero, Finset.sum_const_zero] at hy
    exact hx (e.injective (hy.symm.trans e.map_zero.symm))
  have hT (g : G) (x : π.Space) :
      T i (π.action g x) = (P.normalizedInduction (pieces i) ν).action g (T i x) := by
    change orthogonalComponent I i (e (π.action g x)) =
      (P.normalizedInduction (pieces i) ν).action g (orthogonalComponent I i (e x))
    rw [he, orthogonalComponent_intertwines I hI hOrth hspan]
  let K := J.comp (j i)
  have hK : K.toContinuousLinearMap ≠ 0 := by
    let _ := (hj i).1.1
    obtain ⟨x, hx⟩ := exists_ne (0 : (pieces i).Space)
    intro hz
    apply hx
    apply K.injective
    rw [map_zero]
    exact congrArg (fun L => L x) hz
  have hKL (g : P.zeroLeviSubgroup) (x : (pieces i).Space) :
      K ((pieces i).action g x) = Langlands.Analysis.compactRightRegular μ g (K x) := by
    change J (j i ((pieces i).action g x)) = _
    rw [(hj i).2, hJ]
    rfl
  have hds := zeroLevi_discreteSeries_of_rightRegular P μ (pieces i) (hu i) (hj i).1
    K.toContinuousLinearMap hK hKL
  exact ⟨i, P.isCuspidal_of_zeroLevi_discreteSeries hM hExist hds, hds, hu i,
    exists_isometricIntertwiner huπ (P.isUnitary_normalizedInduction (pieces i) ν hR (hu i) hν)
      hπ (T i) hi hT⟩

end Langlands.RealReductive
