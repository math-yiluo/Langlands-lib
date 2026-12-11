import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ParabolicModulus

/-! # Normalized constant terms of spherical functions

Let `θ` be an endomorphism of the similitude group preserving its hyperspecial subgroup `K`,
and let `f` be a Schwartz–Bruhat function invariant on both sides under `K`. The average over
`K` in the normalized constant term is then trivial, so the normalized constant term at a Levi
element `m` is `δ_P(m) ^ (1/2) ∫_{N_P} f(m u) du`. It is a Schwartz–Bruhat function on the
standard Levi, invariant on both sides under the integral points of the Levi, and its Levi
Satake transform is the Satake transform of `f`, for every character of the diagonal
torus. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Filter TopologicalSpace Langlands.Shimura
open Langlands.HarmonicAnalysis
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

universe u v r

/-- A function invariant under right translation by an open subgroup is locally constant. -/
theorem isLocallyConstant_of_mul_right_invariant {G X : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (U : Subgroup G) (hU : IsOpen (U : Set G)) (f : G → X)
    (hf : ∀ g, ∀ u ∈ U, f (g * u) = f g) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hopen : IsOpen ((fun y => x⁻¹ * y) ⁻¹' (U : Set G)) :=
    hU.preimage (continuous_const.mul continuous_id)
  have hx : x ∈ (fun y => x⁻¹ * y) ⁻¹' (U : Set G) := by
    change x⁻¹ * x ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem
  filter_upwards [hopen.mem_nhds hx] with y hy
  have h := hf x _ hy
  rwa [mul_inv_cancel_left] at h

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {n : ℕ}
  [NeZero n] (C : SimilitudeModel.{u, v} S n) (P : StandardLeviShape C.unitary)

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- For a function invariant on both sides under `K` and an endomorphism preserving `K`, the
twisted average over `K` is the value of the function. -/
theorem setIntegral_K_conj_of_biInvariant (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup) (x : C.G) :
    ∫ k in (C.K.subgroup : Set C.G), f (k⁻¹ * x * θ k) ∂C.normalizedHaar = f x := by
  have hK : MeasurableSet (C.K.subgroup : Set C.G) := C.K.openSubgroup.isOpen.measurableSet
  rw [setIntegral_congr_fun hK (g := fun _ => f x) ?_, setIntegral_const, Measure.real,
    C.normalizedHaar_K, ENNReal.toReal_one, one_smul]
  intro k hk
  exact (hf.2 ⟨θ k, hθ k hk⟩ (k⁻¹ * x)).trans (hf.1 ⟨k⁻¹, C.K.subgroup.inv_mem hk⟩ x)

/-- The normalized constant term of a function invariant on both sides under `K`. -/
theorem normalizedConstantTerm_eq (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup)
    (m : C.standardLevi P) :
    C.normalizedConstantTerm P θ f m =
      (Real.sqrt (C.parabolicModulus P m) : ℝ) *
        ∫ u : C.parabolicRadical P, f (m.val * u.val) ∂C.parabolicRadicalHaar P := by
  unfold normalizedConstantTerm
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h := C.setIntegral_K_conj_of_biInvariant θ hθ f hf (m.val * u.val)
  simp only [← mul_assoc] at h
  exact h

omit [T2Space S] [NeZero n] in
/-- Translates of a Schwartz–Bruhat function restricted to a closed subgroup are integrable
for measures finite on compact sets. -/
theorem integrable_mul_left (f : SchwartzBruhat C.G) (x : C.G) (H : Subgroup C.G)
    (hH : IsClosed (H : Set C.G)) (μ : Measure H) [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun u : H => f (x * u.val)) μ := by
  have he : IsClosedEmbedding (fun u : H => x * u.val) :=
    (Homeomorph.mulLeft x).isClosedEmbedding.comp ⟨IsEmbedding.subtypeVal, by simpa using hH⟩
  exact (f.continuous.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
    (f.hasCompactSupport.comp_isClosedEmbedding he)

/-- The normalized constant term of a spherical function has compact support. -/
theorem hasCompactSupport_normalizedConstantTerm (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup) :
    HasCompactSupport (C.normalizedConstantTerm P θ f) := by
  let A : Set (C.standardParabolic P) := Subtype.val ⁻¹' tsupport f
  have hA : IsCompact A :=
    (show IsClosedEmbedding (Subtype.val : C.standardParabolic P → C.G) from
      ⟨IsEmbedding.subtypeVal, by simpa using C.isClosed_standardParabolic P⟩).isCompact_preimage
      f.hasCompactSupport
  have hc : Continuous (C.parabolicLevi P) := continuous_induced_rng.2 (C.continuous_parabolicLevi P)
  refine HasCompactSupport.intro (hA.image hc) fun m hm => ?_
  rw [C.normalizedConstantTerm_eq P θ hθ f hf]
  have h : ∀ u : C.parabolicRadical P, f (m.val * u.val) = 0 := by
    intro u
    by_contra hne
    exact hm ⟨⟨m.val * u.val, (C.standardParabolic P).mul_mem
      (C.standardLevi_le_standardParabolic P m.property)
      (C.parabolicRadical_le_standardParabolic P u.property)⟩, subset_tsupport _ hne,
      C.parabolicLevi_mul_radical P m.property u.property⟩
  simp only [h, integral_zero, mul_zero]

/-- The normalized constant term of a spherical function is right invariant under the
integral points of the Levi. -/
theorem normalizedConstantTerm_mul_right (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup)
    (m k : C.standardLevi P) (hk : k.val ∈ C.K.subgroup) :
    C.normalizedConstantTerm P θ f (m * k) = C.normalizedConstantTerm P θ f m := by
  have hδ := C.parabolicModulus_eq_one_of_mem_K P k hk
  rw [C.normalizedConstantTerm_eq P θ hθ f hf, C.normalizedConstantTerm_eq P θ hθ f hf,
    C.parabolicModulus_mul, hδ, mul_one]
  congr 1
  have hI : ∫ u, f (m.val * u.val) ∂(C.parabolicRadicalHaar P).map (C.parabolicConj P k) =
      ∫ u, f (m.val * (C.parabolicConj P k u).val) ∂C.parabolicRadicalHaar P :=
    (C.parabolicConj P k).toHomeomorph.measurableEmbedding.integral_map _
  rw [C.map_parabolicConj_of_parabolicModulus_eq_one P k hδ] at hI
  rw [hI]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change f (m.val * k.val * u.val) = f (m.val * (k.val * u.val * k.val⁻¹))
  have h := hf.2 ⟨k.val, hk⟩ (m.val * (k.val * u.val * k.val⁻¹))
  change f (m.val * (k.val * u.val * k.val⁻¹) * k.val) = _ at h
  have he : m.val * (k.val * u.val * k.val⁻¹) * k.val = m.val * k.val * u.val := by group
  rw [he] at h
  exact h

/-- The normalized constant term of a spherical function is left invariant under the
integral points of the Levi. -/
theorem normalizedConstantTerm_mul_left (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup)
    (k m : C.standardLevi P) (hk : k.val ∈ C.K.subgroup) :
    C.normalizedConstantTerm P θ f (k * m) = C.normalizedConstantTerm P θ f m := by
  rw [C.normalizedConstantTerm_eq P θ hθ f hf, C.normalizedConstantTerm_eq P θ hθ f hf,
    C.parabolicModulus_mul, C.parabolicModulus_eq_one_of_mem_K P k hk, one_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change f (k.val * m.val * u.val) = f (m.val * u.val)
  rw [mul_assoc]
  exact hf.1 ⟨k.val, hk⟩ (m.val * u.val)

/-- The normalized constant term of a spherical function is a Schwartz–Bruhat function. -/
theorem normalizedConstantTerm_mem (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup) :
    C.normalizedConstantTerm P θ f ∈ schwartzBruhatSubmodule (C.standardLevi P) :=
  ⟨isLocallyConstant_of_mul_right_invariant (C.leviLevel P).subgroup
      (C.leviLevel P).openSubgroup.isOpen _
      (fun m k hk => C.normalizedConstantTerm_mul_right P θ hθ f hf m k hk),
    C.hasCompactSupport_normalizedConstantTerm P θ hθ f hf⟩

/-- A Schwartz–Bruhat function equal to the normalized constant term of a spherical function
is spherical for the Levi. -/
theorem mem_biInvariant_of_eq_normalizedConstantTerm (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup)
    (fP : SchwartzBruhat (C.standardLevi P))
    (hfP : (fP : C.standardLevi P → ℂ) = C.normalizedConstantTerm P θ f) :
    fP ∈ Hecke.TestFunction.biInvariant (C.leviLevel P).subgroup (C.leviLevel P).subgroup := by
  refine ⟨fun k x => ?_, fun k x => ?_⟩
  · rw [hfP]
    exact C.normalizedConstantTerm_mul_left P θ hθ f hf k.val x k.property
  · rw [hfP]
    exact C.normalizedConstantTerm_mul_right P θ hθ f hf x k.val k.property

/-- The integrand of the Levi Satake transform of the normalized constant term agrees with
the integrand of the Satake transform. -/
theorem leviSatake_integrand_eq (y : Sˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Sˣ) : S)) atTop (𝓝 0)) (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup) (t : C.T) :
    (∫ u : C.leviBorelRadical P, C.normalizedConstantTerm P θ f ⟨t.val * u.val,
        (C.standardLevi P).mul_mem (C.torus_le_standardLevi P t.property) u.property.2⟩
        ∂C.leviBorelRadicalVolume P) * (Real.sqrt (C.leviBorelModulusChar P t) : ℝ) =
      (∫ u : C.N, f (t.val * u.val) ∂C.radicalHaar) * (Real.sqrt (C.borelModulus t) : ℝ) := by
  let tM : C.standardLevi P := ⟨t.val, C.torus_le_standardLevi P t.property⟩
  have h1 : ∀ u : C.leviBorelRadical P,
      C.normalizedConstantTerm P θ f ⟨t.val * u.val,
        (C.standardLevi P).mul_mem (C.torus_le_standardLevi P t.property) u.property.2⟩ =
      (Real.sqrt (C.parabolicModulus P tM) : ℝ) *
        ∫ v : C.parabolicRadical P, f (t.val * (u.val * v.val)) ∂C.parabolicRadicalHaar P := by
    intro u
    rw [C.normalizedConstantTerm_eq P θ hθ f hf]
    have hδ : C.parabolicModulus P ⟨t.val * u.val,
        (C.standardLevi P).mul_mem (C.torus_le_standardLevi P t.property) u.property.2⟩ =
        C.parabolicModulus P tM := by
      rw [show (⟨t.val * u.val, (C.standardLevi P).mul_mem
          (C.torus_le_standardLevi P t.property) u.property.2⟩ : C.standardLevi P) =
          tM * ⟨u.val, u.property.2⟩ from rfl, C.parabolicModulus_mul,
        C.parabolicModulus_eq_one_of_mem_leviBorelRadical P y hy ⟨u.val, u.property.2⟩ u.property,
        mul_one]
    rw [hδ]
    simp only [mul_assoc]
  have h2 : ∫ u : C.leviBorelRadical P, C.normalizedConstantTerm P θ f ⟨t.val * u.val,
        (C.standardLevi P).mul_mem (C.torus_le_standardLevi P t.property) u.property.2⟩
        ∂C.leviBorelRadicalVolume P =
      ∫ u : C.leviBorelRadical P, (Real.sqrt (C.parabolicModulus P tM) : ℝ) *
        ∫ v : C.parabolicRadical P, f (t.val * (u.val * v.val)) ∂C.parabolicRadicalHaar P
        ∂C.leviBorelRadicalVolume P :=
    integral_congr_ae (Eventually.of_forall h1)
  have hmap : ∫ u : C.N, f (t.val * u.val) ∂C.radicalHaar =
      ∫ p : C.leviBorelRadical P × C.parabolicRadical P, f (t.val * (p.1.val * p.2.val))
        ∂((C.leviBorelRadicalVolume P).prod (C.parabolicRadicalHaar P)) := by
    rw [← C.map_radicalEquiv_prod P]
    exact (C.radicalEquiv P).measurableEmbedding.integral_map _
  have hint : Integrable (fun p : C.leviBorelRadical P × C.parabolicRadical P =>
      f (t.val * (p.1.val * p.2.val)))
      ((C.leviBorelRadicalVolume P).prod (C.parabolicRadicalHaar P)) := by
    have h := C.integrable_mul_left f t.val C.N C.isClosed_coe_N C.radicalHaar
    rw [← C.map_radicalEquiv_prod P] at h
    exact (C.radicalEquiv P).measurableEmbedding.integrable_map_iff.1 h
  rw [h2, integral_const_mul, hmap, integral_prod _ hint, C.borelModulus_eq_mul P t,
    NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _)]
  push_cast
  ring

/-- The Levi Satake transform of the normalized constant term of a spherical function is its
Satake transform, when some unit has powers tending to zero. -/
theorem leviSatakeTransform_eq_satakeTransform (y : Sˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Sˣ) : S)) atTop (𝓝 0)) (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup)
    (fP : SchwartzBruhat (C.standardLevi P))
    (hfP : (fP : C.standardLevi P → ℂ) = C.normalizedConstantTerm P θ f) (χ : C.T →* ℂˣ) :
    C.leviSatakeTransform P fP χ = C.satakeTransform f χ := by
  rw [C.leviSatakeTransform_eq, hfP]
  unfold satakeTransform
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h := C.leviSatake_integrand_eq P y hy θ hθ f hf t
  calc _ = ((∫ u : C.leviBorelRadical P, C.normalizedConstantTerm P θ f ⟨t.val * u.val,
          (C.standardLevi P).mul_mem (C.torus_le_standardLevi P t.property) u.property.2⟩
          ∂C.leviBorelRadicalVolume P) * (Real.sqrt (C.leviBorelModulusChar P t) : ℝ)) *
          (χ t : ℂ) := by ring
    _ = _ := by rw [h]; ring

end SimilitudeModel

end Langlands.BaseChange.Unitary
