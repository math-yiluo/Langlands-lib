import Langlands.Representation.RealReductive.FullSliceRegularCharacter

/-!
# Conjugation invariance of regular characters on a full slice

The Weyl discriminant of a linear real reductive group `R : RealReductiveGroup 𝔸 G` is
invariant under conjugation by every element of `G`, with no connectedness hypothesis: the
adjoint action of `g x g⁻¹` is the conjugate of that of `x` by `Ad g`, so the two have the same
characteristic polynomial. When `⁰G = G` and the split Lie component is `0`, a regular character
function of a Hilbert representation is invariant under conjugation at the regular elements.
-/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open scoped ContDiff Manifold Topology NNReal

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-! ## The Weyl discriminant under conjugation -/

/-- The coefficients `D_j` of `det((t + 1) I - Ad g)` are invariant under conjugation. -/
theorem weylDiscriminantCoefficients_mul_mul_inv (g x : G) (j : ℕ) :
    R.weylDiscriminantCoefficients (g * x * g⁻¹) j = R.weylDiscriminantCoefficients x j := by
  unfold weylDiscriminantCoefficients
  have he : (R.adjoint g).conj (R.adjoint x).toLinearMap =
      (R.adjoint (g * x * g⁻¹)).toLinearMap := by
    apply LinearMap.ext
    intro X
    simp only [LinearEquiv.conj_apply_apply, map_mul, map_inv, LinearEquiv.coe_coe,
      LinearEquiv.mul_apply]
    rfl
  rw [← he, LinearEquiv.charpoly_conj]

/-- **The Weyl discriminant is a class function** on `G`. -/
theorem weylDiscriminant_mul_mul_inv (g x : G) :
    R.weylDiscriminant (g * x * g⁻¹) = R.weylDiscriminant x := by
  unfold weylDiscriminant
  exact R.weylDiscriminantCoefficients_mul_mul_inv g x _

/-- A conjugate of `x` is regular if and only if `x` is. -/
theorem isRegular_mul_mul_inv_iff (g x : G) :
    R.IsRegular (g * x * g⁻¹) ↔ R.IsRegular x := by
  unfold IsRegular
  rw [R.weylDiscriminant_mul_mul_inv]

/-! ## Regular characters on a full slice -/

/-- Conjugation `x ↦ y x y⁻¹` as an isomorphism of topological groups. -/
private def conjEquiv (y : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj y
  continuous_toFun := by
    change Continuous fun x : G => y * x * y⁻¹
    fun_prop
  continuous_invFun := by
    change Continuous fun x : G => y⁻¹ * x * y
    fun_prop

private theorem conjEquiv_apply (y x : G) : conjEquiv y x = y * x * y⁻¹ := rfl

private theorem conjEquiv_symm_apply (y x : G) : (conjEquiv y).symm x = y⁻¹ * x * y := rfl

private theorem locallyIntegrable_smul_measure {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [NormedAddCommGroup E] {f : X → E} {m : Measure X}
    (hf : LocallyIntegrable f m) (c : ℝ≥0) : LocallyIntegrable f (c • m) := by
  intro x
  obtain ⟨s, hs, h⟩ := hf x
  refine ⟨s, hs, ?_⟩
  change Integrable f ((c • m).restrict s)
  rw [Measure.restrict_smul]
  exact h.smul_measure ENNReal.coe_ne_top

section Measure

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v, w} G}
  {χ : R.splitComponent →* ℂˣ} {Θ : R.zeroGroup → ℂ}
  (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)

variable [μ.IsHaarMeasure]

include hs in
/-- **A regular character function on a full slice is a class function on the regular set.**
If `⁰G = G` and the split Lie component of `R` is `0`, a regular character function `Θ` of a
Hilbert representation `π` (for a Haar measure of `⁰G`) satisfies `Θ(y g y⁻¹) = Θ(g)` for every
`y ∈ G` and every regular `g`. -/
theorem fullSliceCharacter_mul_mul_inv (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (y g : G) (hg : R.IsRegular g) :
    Θ ((R.fullSliceEquiv h₀).symm (y * g * y⁻¹)) = Θ ((R.fullSliceEquiv h₀).symm g) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).secondCountableTopology
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let : m.IsHaarMeasure := e.isHaarMeasure_map μ
  let D : G → ℂ := Θ ∘ e.symm
  have hD : LocallyIntegrable D m := R.locallyIntegrable_fullSliceCharacter h₀ hs hΘ
  have hTc (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) :
      ∃ T : π.Space →L[ℂ] π.Space, IsTraceClass T ∧
        operatorTrace T = (∫ x, (f : G → ℂ) x * D x ∂m) ∧
        ∀ v : π.Space, Integrable (fun x => (f : G → ℂ) x • π.action x v) m ∧
          T v = ∫ x, (f : G → ℂ) x • π.action x v ∂m := by
    have hf := (R.mem_testFunction_of_fullSlice h₀ hs (χ := χ)).mpr
      ⟨f.contMDiff, f.hasCompactSupport⟩
    obtain ⟨T, hT, ht, hI⟩ := hΘ.2.2 f hf
    refine ⟨T, hT, ht.trans ?_, fun v => ⟨?_, (hI v).2.trans ?_⟩⟩
    · have hmap := e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
        (fun g => (f : G → ℂ) g * D g)
      change (∫ g, (f : G → ℂ) g * D g ∂m) =
        ∫ g : R.zeroGroup, (f : G → ℂ) (e g) * Θ (e.symm (e g)) ∂μ at hmap
      simp only [e.symm_apply_apply] at hmap
      exact hmap.symm
    · exact e.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr (hI v).1
    · exact (e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
        (fun g => (f : G → ℂ) g • π.action g v)).symm
  let φ := conjEquiv y
  let : (m.map φ).IsHaarMeasure := φ.isHaarMeasure_map m
  let κ : ℝ≥0 := Measure.haarScalarFactor (m.map φ) m
  have hκ : m.map φ = κ • m := Measure.isMulLeftInvariant_eq_smul (m.map φ) m
  have hint (F : G → ℂ) : ∫ x, F (φ x) ∂m = κ • ∫ x, F x ∂m := by
    rw [← integral_smul_nnreal_measure, ← hκ]
    exact (φ.toHomeomorph.measurableEmbedding.integral_map F).symm
  have hintV (F : G → π.Space) : ∫ x, F (φ x) ∂m = κ • ∫ x, F x ∂m := by
    rw [← integral_smul_nnreal_measure, ← hκ]
    exact (φ.toHomeomorph.measurableEmbedding.integral_map F).symm
  have htest (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) :
      (∫ x, (f : G → ℂ) x * D (y * x * y⁻¹) ∂m) = ∫ x, (f : G → ℂ) x * D x ∂m := by
    let f' : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G :=
      ⟨fun x => (f : G → ℂ) (y⁻¹ * x * y),
        f.contMDiff.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const),
        f.hasCompactSupport.comp_homeomorph φ.symm.toHomeomorph⟩
    have hf' (x : G) : (f' : G → ℂ) (φ x) = (f : G → ℂ) x := by
      change (f : G → ℂ) (y⁻¹ * (y * x * y⁻¹) * y) = (f : G → ℂ) x
      group
    obtain ⟨T, hT, ht, hI⟩ := hTc f
    obtain ⟨T', hT', ht', hI'⟩ := hTc f'
    have hT'eq : ((κ : ℝ) : ℂ) • T' = ((π.action y).comp T).comp (π.action y⁻¹) := by
      ext v
      rw [smul_apply, (hI' v).2, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, (hI _).2,
        ← ContinuousLinearMap.integral_comp_comm _ (hI _).1]
      have h := hintV (fun x => (f' : G → ℂ) x • π.action x v)
      rw [Complex.coe_smul, ← NNReal.smul_def, ← h]
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [hf' x]
      simp only [conjEquiv_apply, φ, map_mul, ContinuousLinearMap.map_smul, mul_apply_eq_comp]
    calc
      (∫ x, (f : G → ℂ) x * D (y * x * y⁻¹) ∂m)
          = ∫ x, (f' : G → ℂ) (φ x) * D (φ x) ∂m := by
            simp only [hf']
            rfl
      _ = κ • ∫ x, (f' : G → ℂ) x * D x ∂m := hint (fun x => (f' : G → ℂ) x * D x)
      _ = ((κ : ℝ) : ℂ) * operatorTrace T' := by
            rw [ht', NNReal.smul_def, Complex.real_smul]
      _ = operatorTrace (((κ : ℝ) : ℂ) • T') := (operatorTrace_smul _ _ hT').symm
      _ = operatorTrace (((π.action y).comp T).comp (π.action y⁻¹)) := by rw [hT'eq]
      _ = operatorTrace (T.comp ((π.action y⁻¹).comp (π.action y))) :=
            (operatorTraceCyclicity _ _ T _ _ hT).2.2
      _ = operatorTrace T := by
            rw [show (π.action y⁻¹).comp (π.action y) = 1 by
                rw [← ContinuousLinearMap.mul_def, ← map_mul, inv_mul_cancel, map_one],
              ← ContinuousLinearMap.mul_def, mul_one]
      _ = ∫ x, (f : G → ℂ) x * D x ∂m := ht
  have hleft : LocallyIntegrable (fun x => D (y * x * y⁻¹)) m := by
    change LocallyIntegrable (D ∘ φ.toHomeomorph) m
    apply (locallyIntegrable_map_homeomorph φ.toHomeomorph).mp
    change LocallyIntegrable D (Measure.map φ m)
    rw [hκ]
    exact locallyIntegrable_smul_measure hD κ
  have hae : (fun x => D (y * x * y⁻¹)) =ᵐ[m] D := by
    apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, R.lieAlgebra) hleft hD
    intro f hf hcompact
    let fℂ : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G :=
      ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf,
        hcompact.comp_left Complex.ofReal_zero⟩
    simpa only [fℂ, Complex.real_smul] using htest fℂ
  have hc : ContinuousOn D R.regularSet :=
    hΘ.1.comp e.symm.continuous.continuousOn (fun x hx => hx)
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) R.isOpen_regularSet
    (hc.comp φ.continuous.continuousOn
      (fun x hx => (R.isRegular_mul_mul_inv_iff y x).mpr hx))
    hc hg

end Measure

end Langlands.RealReductive.RealReductiveGroup
