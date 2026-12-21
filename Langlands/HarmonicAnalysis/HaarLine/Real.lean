import Langlands.Analysis.Local.HaarLine
import Langlands.HarmonicAnalysis.HaarLine.Quotient
import Langlands.Representation.RealReductive.CartanOrbitalContinuity
import Langlands.Representation.RealReductive.CartanOrbitalNormalization

/-! # Regular real orbital integrals with Haar lines -/

noncomputable section

open Langlands.RealReductive Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure
open scoped Langlands.RealReductive CompactlySupported TensorProduct

namespace Langlands.HaarLine

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

local notation "Z₀" => twistedCentralizer (MonoidHom.id R.zeroGroup)
local notation "orbit₀" => twistedOrbitFunction (MonoidHom.id R.zeroGroup)

variable {γ : R.zeroGroup} {μ μ' : Measure R.zeroGroup}

private theorem realCentralizer_closed (γ : R.zeroGroup) : IsClosed (Z₀ γ : Set R.zeroGroup) := by
  let : T2Space G := R.t2Space
  rw [twistedCentralizer_id]
  exact Set.isClosed_centralizer _

/-- Any two Haar normalizations, on the real group `⁰G` and on the full centralizer,
can be used simultaneously for the regular orbital integral. -/
theorem exists_realOrbitalMeasureData (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (δ : Measure (Z₀ γ)) [δ.IsHaarMeasure] :
    ∃ m : OrbitalMeasureData μ γ, m.centralizer = δ := by
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace (Z₀ γ) := (realCentralizer_closed γ).locallyCompactSpace
  let : SecondCountableTopology (Z₀ γ) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨m⟩ := R.nonempty_orbitalMeasureData_of_isRegular hR μ hγ
  let := m.haar
  let := m.rightInvariant
  let := isMulRightInvariant_of_haar m.centralizer δ
  exact ⟨{ centralizer := δ, quotient := _, compatible := m.compatible.of_haar_change }, rfl⟩

/-- Change of both Haar measures on the real orbital integral. -/
theorem realOrbital_haar_change [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (m : OrbitalMeasureData μ γ) (m' : OrbitalMeasureData μ' γ) (f : R.zeroGroup → ℂ) :
    letI := m.haar
    letI := m'.haar
    orbitalIntegralOn m' f =
      (ratio μ' μ / ratio m'.centralizer m.centralizer) * orbitalIntegralOn m f := by
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace (Z₀ γ) := (realCentralizer_closed γ).locallyCompactSpace
  let := m.haar
  let := m'.haar
  let := m.rightInvariant
  let := m'.rightInvariant
  exact m.compatible.integral_haar_change (realCentralizer_closed γ) m'.compatible (orbit₀ γ f)

/-- The full-centralizer orbit restriction of a compactly supported test is compactly
supported at regular real elements. -/
theorem realOrbit_hasCompactSupport (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    (f : C_c(R.zeroGroup, ℂ)) : HasCompactSupport (orbit₀ γ f) := by
  let h := R.fixedSubalgebra (γ : G)
  let H := R.cartanSubgroup h
  let t : H := ⟨γ, R.mem_cartanSubgroup_fixedSubalgebra γ⟩
  have hh := R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR hγ
  have hHZ : H ≤ Z₀ γ := by
    rw [twistedCentralizer_id]
    exact fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR hh hx t.property).eq
  obtain ⟨B, hB, hb⟩ := R.exists_isCompact_cartanConjOrbit_support hR hh
    (C := {t}) isCompact_singleton (by simpa using hγ) (K := tsupport f) f.hasCompactSupport
  let : T2Space (LeftQuotient (Z₀ γ)) := leftQuotient_t2Space _ (realCentralizer_closed γ)
  apply HasCompactSupport.of_support_subset_isCompact
    (hB.image (continuous_leftQuotientProjection hHZ))
  intro q hq
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  refine ⟨Quotient.mk _ x, hb t (Set.mem_singleton t) _ ?_, rfl⟩
  rw [R.cartanConjOrbit_mk]
  exact subset_tsupport _ hq

/-- Absolute convergence for the actual full-centralizer quotient measure. -/
theorem integrable_realOrbit (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    (m : OrbitalMeasureData μ γ) (f : C_c(R.zeroGroup, ℂ)) :
    Integrable (orbit₀ γ f) m.quotient := by
  let := m.rightInvariant
  let := m.compatible.regular
  have hc : Continuous (orbit₀ γ f) :=
    (leftQuotient_isOpenQuotientMap (Z₀ γ)).isQuotientMap.continuous_iff.mpr
      (f.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  exact hc.integrable_of_hasCompactSupport (realOrbit_hasCompactSupport hR hγ f)

/-- The scalar-valued orbital integral as a complex linear form for fixed measures. -/
def realOrbitalLinear (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    (m : OrbitalMeasureData μ γ) : Module.Dual ℂ C_c(R.zeroGroup, ℂ) where
  toFun f := orbitalIntegralOn m f
  map_add' f g := by
    have h : orbit₀ γ (f + g : C_c(R.zeroGroup, ℂ)) = orbit₀ γ f + orbit₀ γ g := by
      funext q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rfl
    simp only [orbitalIntegralOn, orbitalIntegral, twistedOrbitalIntegral, h, Pi.add_apply]
    exact integral_add (integrable_realOrbit hR hγ m f) (integrable_realOrbit hR hγ m g)
  map_smul' c f := by
    have h : orbit₀ γ (c • f : C_c(R.zeroGroup, ℂ)) = c • orbit₀ γ f := by
      funext q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rfl
    simp only [orbitalIntegralOn, orbitalIntegral, twistedOrbitalIntegral, h, Pi.smul_apply,
      RingHom.id_apply, integral_smul]

/-- Write the integral in the coordinates of `μ` and `m.centralizer` and then undo
those coordinates on both sides. -/
def realOrbitalOf (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    [μ.IsHaarMeasure] (m : OrbitalMeasureData μ γ) :
    C_c(R.zeroGroup, ℂ) ⊗[ℂ] Mes R.zeroGroup →ₗ[ℂ] Mes (Z₀ γ) :=
  letI := m.haar
  (coord m.centralizer).symm.toLinearMap.comp
    ((realOrbitalLinear hR hγ m).comp (testCoord μ C_c(R.zeroGroup, ℂ)).toLinearMap)

/-- The effects of the two changes of basis cancel the change of quotient measure. -/
theorem realOrbitalOf_tmul (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure] (m : OrbitalMeasureData μ γ)
    (m' : OrbitalMeasureData μ' γ) (f : C_c(R.zeroGroup, ℂ)) :
    letI := m'.haar
    realOrbitalOf hR hγ m (f ⊗ₜ[ℂ] vector μ') = orbitalIntegralOn m' f • vector m'.centralizer := by
  let := m.haar
  let := m'.haar
  apply (coord m.centralizer).injective
  change coord m.centralizer ((coord m.centralizer).symm
    (realOrbitalLinear hR hγ m (ratio μ' μ • f))) = _
  rw [LinearEquiv.apply_symm_apply, map_smul, map_smul, coord_vector, smul_eq_mul, smul_eq_mul,
    realOrbital_haar_change m m']
  have hn : ratio m'.centralizer m.centralizer ≠ 0 := by
    unfold ratio
    exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure m'.centralizer m.centralizer).ne'
  change ratio μ' μ * orbitalIntegralOn m f = _
  rw [mul_right_comm, div_mul_cancel₀ _ hn]

/-- Regular orbital integration with values in the full centralizer Haar line.
The initial choice of quotient data disappears by `realOrbital_tmul`. -/
def realOrbital (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G)) :
    C_c(R.zeroGroup, ℂ) ⊗[ℂ] Mes R.zeroGroup →ₗ[ℂ] Mes (Z₀ γ) :=
  letI := R.locallyCompactSpace_zeroGroup
  realOrbitalOf hR hγ (R.nonempty_orbitalMeasureData_of_isRegular hR haar hγ).some

/-- Evaluation in any compatible normalization. -/
theorem realOrbital_tmul (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    [μ.IsHaarMeasure] (m : OrbitalMeasureData μ γ) (f : C_c(R.zeroGroup, ℂ)) :
    letI := m.haar
    realOrbital hR hγ (f ⊗ₜ[ℂ] vector μ) = orbitalIntegralOn m f • vector m.centralizer := by
  let := R.locallyCompactSpace_zeroGroup
  exact realOrbitalOf_tmul hR hγ (R.nonempty_orbitalMeasureData_of_isRegular hR haar hγ).some m f

/-- The evaluation rule at even a single pair of measures determines the map. -/
theorem realOrbital_unique (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    [μ.IsHaarMeasure] (m : OrbitalMeasureData μ γ)
    (L : C_c(R.zeroGroup, ℂ) ⊗[ℂ] Mes R.zeroGroup →ₗ[ℂ] Mes (Z₀ γ))
    (hL : letI := m.haar
          ∀ f : C_c(R.zeroGroup, ℂ), L (f ⊗ₜ[ℂ] vector μ) = orbitalIntegralOn m f • vector m.centralizer) :
    L = realOrbital hR hγ := by
  apply TensorProduct.ext'
  intro f x
  rw [← expand μ x, TensorProduct.tmul_smul, map_smul, map_smul, hL, realOrbital_tmul hR hγ m]

/-- Equality as linear maps, including on sums of test tensors. -/
theorem realOrbitalOf_eq (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    [μ.IsHaarMeasure] (m : OrbitalMeasureData μ γ) :
    realOrbitalOf hR hγ m = realOrbital hR hγ :=
  realOrbital_unique hR hγ m _ (realOrbitalOf_tmul hR hγ m m)

/-- Evaluate the intrinsic map against an arbitrary element of the dual centralizer line. -/
theorem realOrbital_contraction (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    [μ.IsHaarMeasure] (m : OrbitalMeasureData μ γ) (φ : DualMes (Z₀ γ))
    (t : C_c(R.zeroGroup, ℂ) ⊗[ℂ] Mes R.zeroGroup) :
    letI := m.haar
    φ (realOrbital hR hγ t) = dualCoord m.centralizer φ *
      orbitalIntegralOn m (testCoord μ C_c(R.zeroGroup, ℂ) t) := by
  let := m.haar
  rw [← realOrbitalOf_eq hR hγ m]
  change φ (orbitalIntegralOn m (testCoord μ C_c(R.zeroGroup, ℂ) t) • vector m.centralizer) = _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- In the ambient test-distribution pairing the dual ambient factor is the covector of `μ`.
The resulting scalar is intrinsic even when both measures change. -/
theorem realOrbital_pairing (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    [μ.IsHaarMeasure] (m : OrbitalMeasureData μ γ) (φ : DualMes (Z₀ γ))
    (t : C_c(R.zeroGroup, ℂ) ⊗[ℂ] Mes R.zeroGroup) :
    letI := m.haar
    pairing μ (LinearMap.id : Module.Dual ℂ C_c(R.zeroGroup, ℂ) →ₗ[ℂ] _)
      ((dualCoord m.centralizer φ • realOrbitalLinear hR hγ m) ⊗ₜ[ℂ] covector μ) t =
      φ (realOrbital hR hγ t) := by
  let := m.haar
  rw [realOrbital_contraction hR hγ m]
  change ((ratio μ μ • (dualCoord m.centralizer φ • realOrbitalLinear hR hγ m)) :
    Module.Dual ℂ C_c(R.zeroGroup, ℂ)) (testCoord μ C_c(R.zeroGroup, ℂ) t) = _
  rw [ratio_self, one_smul]
  rfl

/-- Pullback by the conjugation `x ↦ g⁻¹ x g`. -/
def realTestConj (g : R.zeroGroup) : C_c(R.zeroGroup, ℂ) →ₗ[ℂ] C_c(R.zeroGroup, ℂ) :=
  CompactlySupportedContinuousMap.compLinearMap
    ((Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)).toCocompactMap

theorem orbitalIntegralOn_conj (m : OrbitalMeasureData μ γ) (g : R.zeroGroup)
    (f : C_c(R.zeroGroup, ℂ)) : orbitalIntegralOn m (realTestConj g f) = orbitalIntegralOn m f := by
  let := m.rightInvariant
  have h : orbit₀ γ (realTestConj g f) = (orbit₀ γ f) ∘ (rightTranslate (Z₀ γ) g) := by
    funext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    change f (g⁻¹ * (x⁻¹ * γ * x) * g) = f ((x * g)⁻¹ * γ * (x * g))
    simp only [mul_inv_rev, mul_assoc]
  simp only [orbitalIntegralOn, orbitalIntegral, twistedOrbitalIntegral, h]
  exact (m.compatible.right_invariant g).integral_comp
    (rightTranslate (Z₀ γ) g).toMeasurableEquiv.measurableEmbedding _

/-- Invariance under conjugation for the map on all tensors. -/
theorem realOrbital_conj (hR : R.IsConnectedRealPoints) (hγ : R.IsRegular (γ : G))
    (g : R.zeroGroup) :
    (realOrbital hR hγ).comp (TensorProduct.map (realTestConj g) LinearMap.id) =
      realOrbital hR hγ := by
  let := R.locallyCompactSpace_zeroGroup
  obtain ⟨m⟩ := R.nonempty_orbitalMeasureData_of_isRegular hR haar hγ
  apply realOrbital_unique hR hγ m
  intro f
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    realOrbital_tmul hR hγ m, orbitalIntegralOn_conj]

end Langlands.HaarLine
