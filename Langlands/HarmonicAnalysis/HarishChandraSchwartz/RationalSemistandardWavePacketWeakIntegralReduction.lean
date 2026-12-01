import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketRadicalAverageProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardRadicalConvergence
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CoefficientIndependence
import Langlands.Representation.Plancherel.ProductInducedDiscreteSeriesOrbit
import Langlands.Representation.Plancherel.CompactProductInducedCoefficients
import Langlands.Representation.Plancherel.ProductInducedOrbitCoefficients
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.Representation.Aubert.General.DynamicOppositeHaarReciprocity
import Langlands.Group.LeftQuotientInversion
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # The common-Levi weak-term integral from its analytic inputs

This module proves `CommonLeviWeakIntegralStatement` from the four analytic inputs stated in
`RationalSemistandardWavePacketWeakIntegralInputs`, following steps (1)–(5) of Waldspurger's
proof of VI.4.1(ii) (pp. 307–310).
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

section WeakPartTranslation

variable {M : Type*} [Group M] {A : Type*} [CommGroup A] (j : A →* M)

/-- The weak part is additive on the sum of the weak and positive exponent spaces. -/
theorem weakPart_add_of_mem {φ₁ φ₂ : M → ℂ}
    (h₁ : φ₁ ∈ weakExponentSpace j ⊔ positiveExponentSpace j)
    (h₂ : φ₂ ∈ weakExponentSpace j ⊔ positiveExponentSpace j) :
    weakPart j (φ₁ + φ₂) = weakPart j φ₁ + weakPart j φ₂ := by
  obtain ⟨hw₁, hp₁⟩ := weakPart_mem_and_positivePart_mem j h₁
  obtain ⟨hw₂, hp₂⟩ := weakPart_mem_and_positivePart_mem j h₂
  refine weakPart_eq_of_mem j (Submodule.add_mem _ hw₁ hw₂) ?_
  have e : φ₁ + φ₂ - (weakPart j φ₁ + weakPart j φ₂) =
      positivePart j φ₁ + positivePart j φ₂ := by
    simp only [positivePart]
    abel
  rw [e]
  exact Submodule.add_mem _ hp₁ hp₂

/-- The weak part commutes with scalars on the sum of the weak and positive exponent spaces. -/
theorem weakPart_smul_of_mem {φ : M → ℂ}
    (h : φ ∈ weakExponentSpace j ⊔ positiveExponentSpace j) (s : ℂ) :
    weakPart j (s • φ) = s • weakPart j φ := by
  obtain ⟨hw, hp⟩ := weakPart_mem_and_positivePart_mem j h
  refine weakPart_eq_of_mem j (Submodule.smul_mem _ s hw) ?_
  have e : s • φ - s • weakPart j φ = s • positivePart j φ := by
    simp only [positivePart, smul_sub]
  rw [e]
  exact Submodule.smul_mem _ s hp

/-- **The weak part commutes with translations.** For `φ` in the sum of the weak and positive
exponent spaces, a scalar `s`, a left translation by `m₀` and a right translation by an element
`z` commuting with `j(A)`, the weak part of `y ↦ s φ(m₀ y z)` is `y ↦ s φ^w(m₀ y z)`. -/
theorem weakPart_translate {φ : M → ℂ}
    (h : φ ∈ weakExponentSpace j ⊔ positiveExponentSpace j)
    (s : ℂ) (m₀ z : M) (hz : ∀ a, Commute z (j a)) :
    weakPart j (fun y => s * φ (m₀ * y * z)) = fun y => s * weakPart j φ (m₀ * y * z) := by
  let L : Module.End ℂ (M → ℂ) :=
    { toFun := fun ψ y => s * ψ (m₀ * y * z)
      map_add' := fun ψ₁ ψ₂ => by
        funext y
        simp only [Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hL : ∀ a, Commute (componentRightTranslation j a) L := by
    intro a
    refine LinearMap.ext fun ψ => funext fun y => ?_
    change componentRightTranslation j a (L ψ) y = L (componentRightTranslation j a ψ) y
    rw [componentRightTranslation_apply]
    change s * ψ (m₀ * (y * j a) * z) = s * componentRightTranslation j a ψ (m₀ * y * z)
    rw [componentRightTranslation_apply]
    simp only [mul_assoc, (hz a).eq]
  have hmap : ∀ S : Set (A → ℂ), ∀ ψ ∈ (⨆ χ ∈ S, jointGenEigenspace (componentRightTranslation j) χ),
      L ψ ∈ ⨆ χ ∈ S, jointGenEigenspace (componentRightTranslation j) χ := by
    intro S ψ hψ
    have hle : (⨆ χ ∈ S, jointGenEigenspace (componentRightTranslation j) χ) ≤
        (⨆ χ ∈ S, jointGenEigenspace (componentRightTranslation j) χ).comap L :=
      iSup₂_le fun χ hχ ψ' hψ' =>
        (le_iSup₂ (f := fun χ (_ : χ ∈ S) => jointGenEigenspace (componentRightTranslation j) χ)
          χ hχ) (mapsTo_jointGenEigenspace_of_commute _ hL χ hψ')
    exact hle hψ
  obtain ⟨hw, hp⟩ := weakPart_mem_and_positivePart_mem j h
  have hLw : L (weakPart j φ) ∈ weakExponentSpace j := hmap (unitaryExponents A) _ hw
  have hLp : L (positivePart j φ) ∈ positiveExponentSpace j := hmap (unitaryExponents A)ᶜ _ hp
  refine weakPart_eq_of_mem j (w := L (weakPart j φ)) hLw ?_
  have e : (fun y => s * φ (m₀ * y * z)) - L (weakPart j φ) = L (positivePart j φ) := by
    funext y
    change s * φ (m₀ * y * z) - s * weakPart j φ (m₀ * y * z) =
      s * positivePart j φ (m₀ * y * z)
    simp only [positivePart, Pi.sub_apply, mul_sub]
  rw [e]
  exact hLp

end WeakPartTranslation

section CompressedFixed

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An endomorphism commuting with a smooth representation fixes every compressed image of a
vector it fixes: if `E w = w`, then `E (T_g^n w) = T_g^n w` for the compressed action `T_g`. -/
theorem compressedAction_pow_apply_of_commute (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) (E : V →ₗ[ℂ] V)
    (hE : ∀ x Y, E (ρ x Y) = ρ x (E Y)) (w : fixedVectors ρ K.toSubgroup) (hw : E w.val = w.val)
    (n : ℕ) :
    E ((Jacquet.compressedAction ρ hρ K hK g ^ n) w).val =
      ((Jacquet.compressedAction ρ hρ K hK g ^ n) w).val := by
  let Fh : Representation.IntertwiningMap ρ ρ := E.intertwiningMap_of_isIntertwiningMap ρ ρ hE
  have hnat := Module.End.commute_pow_left_of_commute
    (Jacquet.compressedAction_natural ρ ρ hρ hρ K hK g Fh).symm n
  have hw' : fixedVectorsMap Fh K.toSubgroup w = w := Subtype.ext hw
  have h2 : (Jacquet.compressedAction ρ hρ K hK g ^ n) (fixedVectorsMap Fh K.toSubgroup w) =
      fixedVectorsMap Fh K.toSubgroup ((Jacquet.compressedAction ρ hρ K hK g ^ n) w) :=
    LinearMap.congr_fun hnat w
  rw [hw'] at h2
  exact (congrArg Subtype.val h2).symm

end CompressedFixed

section ErrorBound

/-- **The non-weak part of the truncation tends to `0`.** This is the analytic core of
Waldspurger's bound (4) in the proof of VI.4.1(ii). Let `P_n = ∫_O μ(ω) f_n(ω) dω` and
suppose that, from some `N` on, `μ f_n - D_n μ g_n = μ D_n p_n` pointwise, where
`|D_n| = δ^{n/2}`, `|p_n| ≤ A δ^{n/2} rⁿ` with `0 ≤ r < 1`, and `|μ| ≤ B`. Then
`s δ^{-n} vol (P_n - D_n ∫_O μ g_n) → 0` for all scalars `s` and `vol`. -/
theorem tendsto_weakError_of_bound {O : Type*} [MeasurableSpace O] (μO : Measure O)
    [IsFiniteMeasure μO] (sm vol : ℂ) (δ : ℝ≥0) (hδ : δ ≠ 0) (D : ℕ → ℂ)
    (hD : ∀ n, ‖D n‖ = (NNReal.sqrt δ : ℝ) ^ n) (P : ℕ → ℂ) (dens : O → ℂ) (f g p : ℕ → O → ℂ)
    (Bd A r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hBd : ∀ ω, ‖dens ω‖ ≤ Bd) (N : ℕ)
    (hP : ∀ n, P n = ∫ ω, dens ω * f n ω ∂μO)
    (hf : ∀ n, Integrable (fun ω => dens ω * f n ω) μO)
    (hg : ∀ n, Integrable (fun ω => dens ω * g n ω) μO)
    (hsplit : ∀ n, N ≤ n → ∀ ω,
      dens ω * f n ω - D n * (dens ω * g n ω) = dens ω * (D n * p n ω))
    (hp : ∀ n, N ≤ n → ∀ ω, ‖p n ω‖ ≤ A * (NNReal.sqrt δ : ℝ) ^ n * r ^ n) :
    Tendsto (fun n : ℕ => sm * ((((δ : ℝ) ^ n)⁻¹ : ℝ) •
      (vol * (P n - D n * ∫ ω, dens ω * g n ω ∂μO)))) atTop (𝓝 0) := by
  refine squeeze_zero_norm'
    (a := fun n : ℕ => ‖sm‖ * ‖vol‖ * (Bd * A * μO.real Set.univ) * r ^ n) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hsq : (NNReal.sqrt δ : ℝ) ^ n * (NNReal.sqrt δ : ℝ) ^ n = (δ : ℝ) ^ n := by
      rw [← mul_pow, ← NNReal.coe_mul, NNReal.mul_self_sqrt]
    have hbound : ∀ ω, ‖dens ω * (D n * p n ω)‖ ≤ Bd * A * (δ : ℝ) ^ n * r ^ n := by
      intro ω
      rw [norm_mul, norm_mul, hD n]
      calc _ ≤ Bd * ((NNReal.sqrt δ : ℝ) ^ n * (A * (NNReal.sqrt δ : ℝ) ^ n * r ^ n)) :=
            mul_le_mul (hBd ω) (mul_le_mul_of_nonneg_left (hp n hn ω) (by positivity))
              (by positivity) ((norm_nonneg _).trans (hBd ω))
        _ = Bd * A * ((NNReal.sqrt δ : ℝ) ^ n * (NNReal.sqrt δ : ℝ) ^ n) * r ^ n := by ring
        _ = _ := by rw [hsq]
    have hPL : P n - D n * ∫ ω, dens ω * g n ω ∂μO = ∫ ω, dens ω * (D n * p n ω) ∂μO := by
      rw [hP n, ← integral_const_mul, ← integral_sub (hf n) ((hg n).const_mul _)]
      exact integral_congr_ae (Filter.Eventually.of_forall (hsplit n hn))
    have hint_le := norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (f := MeasureTheory.ae μO) hbound)
    have hδn : (0 : ℝ) < (δ : ℝ) ^ n := pow_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hδ)) n
    rw [hPL, norm_mul, norm_smul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hδn.le)]
    calc _ ≤ ‖sm‖ * (((δ : ℝ) ^ n)⁻¹ *
          (‖vol‖ * (Bd * A * (δ : ℝ) ^ n * r ^ n * μO.real Set.univ))) := by gcongr
      _ = ‖sm‖ * ‖vol‖ * (Bd * A * μO.real Set.univ) * r ^ n *
          (((δ : ℝ) ^ n)⁻¹ * (δ : ℝ) ^ n) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hδn.ne', mul_one]
  · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (‖sm‖ * ‖vol‖ * (Bd * A * μO.real Set.univ))

end ErrorBound

namespace RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

section DynamicTranslation

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (τ : Fˣ)

/-- Two-sided translates by points of the dynamic Levi of a function with a constant term along
the powers of `χ(τ)` have constant terms. -/
theorem hasDynamicConstantTerm_translate {f : rationalPoints G → ℂ}
    (h : Jacquet.HasDynamicConstantTerm χ τ f) (m₀ z : Jacquet.dynamicLeviPoints χ) :
    Jacquet.HasDynamicConstantTerm χ τ
      (fun x => f ((m₀ : rationalPoints G) * x * (z : rationalPoints G))) := by
  have hz : Jacquet.HasDynamicConstantTerm χ τ (fun x => f (x * (z : rationalPoints G))) :=
    ⟨_, (Jacquet.isRightFinite_comp_mul_right χ τ (h.isRightFinite χ τ) z).smul
      (Jacquet.dynamicHalfModulus χ z), (h.isDynamicConstantTerm χ τ).mul_right χ τ z⟩
  exact ⟨_, (Jacquet.isRightFinite_comp_mul_left χ τ (hz.isRightFinite χ τ) m₀).smul
    (Jacquet.dynamicHalfModulus χ m₀), (hz.isDynamicConstantTerm χ τ).mul_left χ τ m₀⟩

/-- A constant term along the powers of `χ(τ)` lies in the sum of the weak and positive exponent
spaces for right translation by those powers. -/
theorem dynamicConstantTerm_mem_sup {f : rationalPoints G → ℂ}
    (h : Jacquet.HasDynamicConstantTerm χ τ f) :
    Jacquet.dynamicConstantTerm χ τ f ∈
      weakExponentSpace (zpowersHom _ (Jacquet.dynamicCocharPoint χ τ)) ⊔
        positiveExponentSpace (zpowersHom _ (Jacquet.dynamicCocharPoint χ τ)) :=
  mem_sup_of_isRightFinite _ (h.isRightFinite χ τ)

/-- **Translation of the weak constant term.** For `f` with a constant term along the powers of
`χ(τ)` and points `m₀, z` of the dynamic Levi, the weak part of the constant term of
`x ↦ f(m₀ x z)` is `y ↦ δ^{1/2}(m₀) δ^{1/2}(z) f^w_P(m₀ y z)`. -/
theorem weakPart_dynamicConstantTerm_translate {f : rationalPoints G → ℂ}
    (h : Jacquet.HasDynamicConstantTerm χ τ f) (m₀ z : Jacquet.dynamicLeviPoints χ) :
    weakPart (zpowersHom _ (Jacquet.dynamicCocharPoint χ τ))
        (Jacquet.dynamicConstantTerm χ τ
          (fun x => f ((m₀ : rationalPoints G) * x * (z : rationalPoints G)))) =
      fun y => (Jacquet.dynamicHalfModulus χ m₀ * Jacquet.dynamicHalfModulus χ z) *
        weakPart (zpowersHom _ (Jacquet.dynamicCocharPoint χ τ))
          (Jacquet.dynamicConstantTerm χ τ f) (m₀ * y * z) := by
  have hz : Jacquet.HasDynamicConstantTerm χ τ (fun x => f (x * (z : rationalPoints G))) :=
    ⟨_, (Jacquet.isRightFinite_comp_mul_right χ τ (h.isRightFinite χ τ) z).smul
      (Jacquet.dynamicHalfModulus χ z), (h.isDynamicConstantTerm χ τ).mul_right χ τ z⟩
  have e1 : Jacquet.dynamicConstantTerm χ τ
      (fun x => f ((m₀ : rationalPoints G) * x * (z : rationalPoints G))) =
      fun y => (Jacquet.dynamicHalfModulus χ m₀ * Jacquet.dynamicHalfModulus χ z) *
        Jacquet.dynamicConstantTerm χ τ f (m₀ * y * z) := by
    rw [Jacquet.dynamicConstantTerm_mul_left χ τ hz m₀, Jacquet.dynamicConstantTerm_mul_right χ τ h z]
    funext y
    ring
  rw [e1]
  refine weakPart_translate _ (dynamicConstantTerm_mem_sup χ τ h) _ m₀ z fun a => ?_
  exact ((Jacquet.dynamicCocharPoint_commute χ τ z).zpow_left (Multiplicative.toAdd a)).symm

theorem dynamicHalfModulus_one : Jacquet.dynamicHalfModulus χ 1 = 1 := by
  simp [Jacquet.dynamicHalfModulus]

theorem dynamicHalfModulus_pow (m : Jacquet.dynamicLeviPoints χ) (n : ℕ) :
    Jacquet.dynamicHalfModulus χ (m ^ n) = Jacquet.dynamicHalfModulus χ m ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, dynamicHalfModulus_one]
  | succ n ih => rw [pow_succ, Jacquet.dynamicHalfModulus_mul, ih, pow_succ]

end DynamicTranslation

section OppositeHalfModulus

variable {q : SemistandardSpectralIndex i} (r : CocharacterPresentation hG q)

/-- **Reciprocity of the half moduli.** For a presenting cocharacter `χ` of `q` and `x` in the
literal Levi `M'`, `δ_{U'}(x)^{1/2} δ_{Ū'}(x)^{1/2} = 1`, where `U'` is the radical of `q` and
`Ū' = U(χ⁻¹)(F)` the opposite radical. -/
theorem sqrt_unipotentModulus_mul_oppositeHalfModulus (x : levi q) :
    ((NNReal.sqrt (semistandardUnipotentModulus q x : ℝ≥0) : ℝ) : ℂ) *
      Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
        (Subgroup.inclusion (levi_le_oppositeDynamicLevi r) x) = 1 := by
  have hlevi : levi q = (Dynamic.centralizer r.hom).carrier (Over.mk (𝟙 _)) := by
    change q.levi.carrier (Over.mk (𝟙 _)) = _
    rw [← r.levi_eq]
  have hrad : radical q = (Dynamic.unipotent r.hom).carrier (Over.mk (𝟙 _)) := by
    change q.radical.carrier (Over.mk (𝟙 _)) = _
    rw [← r.radical_eq]
  have hMU : levi q ≤ Subgroup.normalizer
      (BruhatTits.DynamicUnipotentContainment.unipotentPoints
        (Dynamic.inverseCocharacter r.hom) : Set (rationalPoints G)) :=
    fun y hy => Jacquet.dynamicLeviPoints_le_normalizer_radical _ (levi_le_oppositeDynamicLevi r hy)
  have h := RationalPointFamily.dynamicOppositeHaarReciprocity_of_reflection_centralSplitTorus
    relativeRootReflectionExistence centralSplitTorusCharacter hG r.hom
    (BruhatTits.DynamicUnipotentContainment.unipotentPoints (Dynamic.inverseCocharacter r.hom))
    (levi q) (radical q) rfl hlevi hrad
    (BruhatTits.DynamicUnipotentContainment.isClosed_unipotentPoints _)
    (isClosed_semistandardRadicalPoints q) hMU
    (semistandardLeviPoints_le_normalizer_radicalPoints q) x
  have hv : (HaarModulus.closedRestrictCharacter _
      (BruhatTits.DynamicUnipotentContainment.isClosed_unipotentPoints
        (Dynamic.inverseCocharacter r.hom)) (levi q) hMU x : ℝ≥0) *
      (semistandardUnipotentModulus q x : ℝ≥0) = 1 :=
    (Units.val_mul _ _).symm.trans ((congrArg Units.val h).trans Units.val_one)
  have e1 : Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
      (Subgroup.inclusion (levi_le_oppositeDynamicLevi r) x) =
      ((NNReal.sqrt (HaarModulus.closedRestrictCharacter _
        (BruhatTits.DynamicUnipotentContainment.isClosed_unipotentPoints
          (Dynamic.inverseCocharacter r.hom)) (levi q) hMU x : ℝ≥0) : ℝ) : ℂ) := rfl
  rw [e1, mul_comm, ← Complex.ofReal_mul, ← NNReal.coe_mul, ← NNReal.sqrt_mul, hv]
  simp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
/-- The value at `τ` of the inverse cocharacter `χ⁻¹` is the inverse of the point `χ(τ)` of the
literal Levi. -/
theorem dynamicCocharPoint_inverseCocharacter_eq (τ : Fˣ) :
    Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ =
      (Subgroup.inclusion (levi_le_oppositeDynamicLevi r) (presentationPoint r τ))⁻¹ :=
  Subtype.ext (BruhatTits.DynamicUnipotentContainment.cocharPoint_inverseCocharacter r.hom τ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
theorem coe_dynamicCocharPoint_inverse_pow (τ : Fˣ) (n : ℕ) :
    ((Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n :
        Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter r.hom)) : rationalPoints G) =
      (((presentationPoint r τ : levi q) : rationalPoints G) ^ n)⁻¹ := by
  rw [Subgroup.coe_pow, ← inv_pow]
  congr 1
  exact BruhatTits.DynamicUnipotentContainment.cocharPoint_inverseCocharacter r.hom τ

/-- `δ_{Ū'}(χ(τ)⁻¹)^{1/2} = δ_{U'}(χ(τ))^{1/2}`. -/
theorem oppositeHalfModulus_dynamicCocharPoint (τ : Fˣ) :
    Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
        (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ) =
      ((NNReal.sqrt (semistandardUnipotentModulus q (presentationPoint r τ) : ℝ≥0) : ℝ) : ℂ) := by
  have h1 := sqrt_unipotentModulus_mul_oppositeHalfModulus r (presentationPoint r τ)
  have h2 : Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
        (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ) *
      Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
        (Subgroup.inclusion (levi_le_oppositeDynamicLevi r) (presentationPoint r τ)) = 1 := by
    rw [← Jacquet.dynamicHalfModulus_mul, dynamicCocharPoint_inverseCocharacter_eq, inv_mul_cancel,
      dynamicHalfModulus_one]
  have hne := Jacquet.dynamicHalfModulus_ne_zero (Dynamic.inverseCocharacter r.hom)
    (Subgroup.inclusion (levi_le_oppositeDynamicLevi r) (presentationPoint r τ))
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

theorem oppositeHalfModulus_pow_mul_pow (τ : Fˣ) (n : ℕ) :
    Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
        (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n) *
      Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
        (Subgroup.inclusion (levi_le_oppositeDynamicLevi r) (presentationPoint r τ) ^ n) = 1 := by
  rw [dynamicHalfModulus_pow, dynamicHalfModulus_pow, ← mul_pow, ← Jacquet.dynamicHalfModulus_mul,
    dynamicCocharPoint_inverseCocharacter_eq, inv_mul_cancel, dynamicHalfModulus_one, one_pow]

/-- At the powers of `χ(τ)⁻¹`, the weak constant term along `P̄'` is the weak part of the
constant term at the corresponding powers of `χ⁻¹(τ)`. -/
theorem oppositeWeakConstantTerm_inv_pow (τ : Fˣ) (φ : rationalPoints G → ℂ) (n : ℕ) :
    oppositeWeakConstantTerm r τ φ ((presentationPoint r τ ^ n)⁻¹) =
      weakPart (zpowersHom _ (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ))
        (Jacquet.dynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ)
        (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n) := by
  unfold oppositeWeakConstantTerm
  congr 1
  apply Subtype.ext
  rw [coe_dynamicCocharPoint_inverse_pow]
  show (((presentationPoint r τ ^ n)⁻¹ : levi q) : rationalPoints G) = _
  rw [Subgroup.coe_inv, Subgroup.coe_pow]

theorem oppositeWeakConstantTerm_add (τ : Fˣ) {φ₁ φ₂ : rationalPoints G → ℂ}
    (h₁ : Jacquet.HasDynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ₁)
    (h₂ : Jacquet.HasDynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ₂) (x : levi q) :
    oppositeWeakConstantTerm r τ (φ₁ + φ₂) x =
      oppositeWeakConstantTerm r τ φ₁ x + oppositeWeakConstantTerm r τ φ₂ x := by
  unfold oppositeWeakConstantTerm
  rw [Jacquet.dynamicConstantTerm_add _ τ h₁ h₂,
    weakPart_add_of_mem _ (dynamicConstantTerm_mem_sup _ τ h₁) (dynamicConstantTerm_mem_sup _ τ h₂)]
  rfl

theorem oppositeWeakConstantTerm_smul (τ : Fˣ) {φ : rationalPoints G → ℂ}
    (h : Jacquet.HasDynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ) (s : ℂ)
    (x : levi q) :
    oppositeWeakConstantTerm r τ (s • φ) x = s * oppositeWeakConstantTerm r τ φ x := by
  unfold oppositeWeakConstantTerm
  rw [Jacquet.dynamicConstantTerm_smul _ τ h, weakPart_smul_of_mem _ (dynamicConstantTerm_mem_sup _ τ h)]
  rfl

/-- **Splitting off the weak term at `χ(τ)⁻ⁿ`.** Write `c = χ⁻¹(τ) = χ(τ)⁻¹` and
`D = δ_{Ū'}^{1/2}`. If `D(cⁿ)⁻¹ φ(cⁿ)` is the constant term `φ_{P̄'}(cⁿ)`, then for every scalar
`z`, `z φ(χ(τ)⁻ⁿ) - D(cⁿ) z φ^w_{P̄'}(χ(τ)⁻ⁿ) = z D(cⁿ) φ^+_{P̄'}(cⁿ)`. -/
theorem sub_weak_eq_positive_of_constantTerm (τ : Fˣ) (φ : rationalPoints G → ℂ) (n : ℕ) (z : ℂ)
    (h : (Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
            (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n))⁻¹ *
          φ ((Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n :
              Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter r.hom)) : rationalPoints G) =
        Jacquet.dynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ
          (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n)) :
    z * φ (((presentationPoint r τ : levi q) : rationalPoints G) ^ n)⁻¹ -
        Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
            (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n) *
          (z * oppositeWeakConstantTerm r τ φ ((presentationPoint r τ ^ n)⁻¹)) =
      z * (Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
            (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n) *
          oppositePositiveConstantTerm r τ φ
            (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n)) := by
  rw [coe_dynamicCocharPoint_inverse_pow] at h
  have hD := Jacquet.dynamicHalfModulus_ne_zero (Dynamic.inverseCocharacter r.hom)
    (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n)
  have hval : φ (((presentationPoint r τ : levi q) : rationalPoints G) ^ n)⁻¹ =
      Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter r.hom)
          (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n) *
        Jacquet.dynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ
          (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n) := by
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hpos : oppositePositiveConstantTerm r τ φ
      (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n) =
      Jacquet.dynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ
          (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n) -
        weakPart (zpowersHom _ (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ))
          (Jacquet.dynamicConstantTerm (Dynamic.inverseCocharacter r.hom) τ φ)
          (Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter r.hom) τ ^ n) := rfl
  rw [hval, oppositeWeakConstantTerm_inv_pow, hpos]
  ring

end OppositeHalfModulus

section Coefficients

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Model" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "rep" t:max => orbitRepresentative (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sq" t:max => orbitRepresentative_isSquareIntegrable
  (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "center" t:max => (Model t).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (rep t)

/-- **Constant terms of the orbit coefficients along dynamic parabolics** (Waldspurger,
Proposition I.6.2, for the induced representations). Every orbit coefficient `E^G_P Y_ω` is a
coefficient of the admissible normalized induced representation `I_P^G A` of a representative
`A` of `ω`, so it has a constant term along the powers of `χ(τ)` when `τⁿ → 0`. -/
theorem hasDynamicConstantTerm_componentCoefficient
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta) (Y : Sections t)
    (ω : GlobalForm.OrbitPoint a ha mu t) :
    Jacquet.HasDynamicConstantTerm χ τ (C.componentCoefficient t Y ω) := by
  have := hG.smooth
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  have hcover : ∀ g : rationalPoints G, ∃ p ∈ parabolic t.1, ∃ k ∈ ((d t.1).compact : Set _),
      g = p * k := fun g => by
    obtain ⟨p, k, hg⟩ := (d t.1).factorization g
    exact ⟨p, p.property, k, k.property, hg⟩
  let : CompactSpace (Induction.LeftQuotient (parabolic t.1)) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
      (d t.1).isCompact hcover
  obtain ⟨A, rfl⟩ := unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective
    (Model t).normCharacters (rep t) (center t) (central t) (mu t.1) (sq t) ω
  have hX := normalizedInductionFunctor_obj_isAdmissible (decomposition t.1)
    (isClosed_radical t.1) (d t.1).projection_continuous A.val.obj A.val.property.2
  have hrep := congrArg (fun f : LocallyConstant (rationalPoints G) ℂ =>
    (⇑f : rationalPoints G → ℂ))
    (SourcePacket.coefficientMap_representative hG (Model t) (C.presentation t.1) (d t.1) (rep t)
      (center t) (central t) (mu t.1) (sq t) Y A)
  refine (Jacquet.dynamicConstantTerm_spec χ τ hτ _ hX ?_).1
  refine (congrArg (fun f : rationalPoints G → ℂ => f ∈ coefficientFunctionSpace
    ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj A.val.obj))
    hrep).mpr ?_
  have hmem := (CompactInduction.range_coefficientMap (decomposition t.1) (isClosed_radical t.1)
    A.val.obj (d t.1).compact (d t.1).isCompact (isClosed_parabolic t.1)
    (d t.1).projection_continuous hcover (ambient_modularCharacter hG)
    (parabolic_modularCharacter hG (Model t) (C.presentation t.1) (d t.1))
    A.val.property.2).le (LinearMap.mem_range_self _ (Y.val A))
  obtain ⟨s, hs⟩ := hmem
  rw [coefficientFunctionSpace_eq_map]
  refine ⟨_, ⟨s, rfl⟩, ?_⟩
  exact (congrArg DFunLike.coe hs).trans rfl

/-- Translation of an orbit coefficient by the product action. -/
theorem componentCoefficient_act (t : Theta) (g : rationalPoints G × rationalPoints G)
    (Y : Sections t) (ω : GlobalForm.OrbitPoint a ha mu t) (x : rationalPoints G) :
    C.componentCoefficient t ((act t) g Y) ω x = C.componentCoefficient t Y ω (g.2⁻¹ * x * g.1) :=
  componentCoefficient_smoothAction hG a ha mu d C.presentation t g Y ω x

/-- **Translation of the weak constant term of an orbit coefficient** (Waldspurger, proof of
VI.4.1(ii), p. 309). If `g₁ = χ(τ)ⁿ u'`, then the weak constant term along `P̄'` at `χ(τ)⁻ⁿ` of
the coefficient of the translate `(g₁, m⁻¹) · v` is
`δ_{Ū'}(m)^{1/2} δ_{Ū'}(χ(τ)ⁿ)^{1/2} (ρ(u') E^G_P v_ω)^w_{P̄'}(m)`. -/
theorem oppositeWeakConstantTerm_translate (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta)
    (q : SemistandardSpectralIndex i) (v : Sections t) (m : levi q)
    (ω : GlobalForm.OrbitPoint a ha mu t) (g₁ u' : rationalPoints G) (n : ℕ)
    (hg : g₁ = ((presentationPoint (C.presentation q) τ : levi q) : rationalPoints G) ^ n * u') :
    oppositeWeakConstantTerm (C.presentation q) τ
        (C.componentCoefficient t ((act t) (g₁, 1) ((act t) (1, (m : rationalPoints G)⁻¹) v)) ω)
        ((presentationPoint (C.presentation q) τ ^ n)⁻¹) =
      Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
          (Subgroup.inclusion (levi_le_oppositeDynamicLevi (C.presentation q)) m) *
        Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
          (Subgroup.inclusion (levi_le_oppositeDynamicLevi (C.presentation q))
            (presentationPoint (C.presentation q) τ) ^ n) *
        oppositeWeakConstantTerm (C.presentation q) τ
          (fun g => C.componentCoefficient t v ω (g * u')) m := by
  subst hg
  have hφ : Jacquet.HasDynamicConstantTerm (Dynamic.inverseCocharacter (C.presentation q).hom) τ
      (fun g => C.componentCoefficient t v ω (g * u')) := by
    have h := hasDynamicConstantTerm_componentCoefficient C
      (Dynamic.inverseCocharacter (C.presentation q).hom) τ hτ t ((act t) (u', 1) v) ω
    have e : (⇑(C.componentCoefficient t ((act t) (u', 1) v) ω)) =
        fun g => C.componentCoefficient t v ω (g * u') := by
      funext g
      refine (componentCoefficient_act C t _ _ ω g).trans ?_
      simp only [inv_one, one_mul]
    rwa [e] at h
  have hfun : (⇑(C.componentCoefficient t ((act t)
      (((presentationPoint (C.presentation q) τ : levi q) : rationalPoints G) ^ n * u', 1)
      ((act t) (1, (m : rationalPoints G)⁻¹) v)) ω)) =
      fun x => C.componentCoefficient t v ω
        (((Subgroup.inclusion (levi_le_oppositeDynamicLevi (C.presentation q)) m :
            Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter (C.presentation q).hom)) :
              rationalPoints G) * x *
          ((Subgroup.inclusion (levi_le_oppositeDynamicLevi (C.presentation q))
            (presentationPoint (C.presentation q) τ) ^ n :
              Jacquet.dynamicLeviPoints (Dynamic.inverseCocharacter (C.presentation q).hom)) :
                rationalPoints G) * u') := by
    funext x
    refine (componentCoefficient_act C t _ _ ω x).trans ?_
    refine (componentCoefficient_act C t _ _ ω _).trans ?_
    simp only [inv_one, one_mul, mul_one, inv_inv, Subgroup.coe_inclusion, Subgroup.coe_pow,
      mul_assoc]
  unfold oppositeWeakConstantTerm
  rw [hfun, weakPart_dynamicConstantTerm_translate _ τ hφ]
  beta_reduce
  congr 2
  apply Subtype.ext
  simp [mul_assoc]

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

set_option hygiene false in
local notation "dens" t:max => GlobalForm.componentDensity hG a ha mu C.presentation Q t
set_option hygiene false in
local notation "orbitMeasure" t:max => GlobalSynthesis.componentOrbitMeasure a ha mu hindex t

/-- The orbit integrand `ω ↦ μ(ω) E^G_P Y_ω(g)` of a wave packet is integrable. -/
theorem componentOrbitIntegrable (t : Theta) (Y : Sections t) (g : rationalPoints G) :
    Integrable (fun ω => (dens t) ω * C.componentCoefficient t Y ω g) (orbitMeasure t) := by
  let : CompactSpace (GlobalForm.OrbitPoint a ha mu t) :=
    SourcePacket.sourceOrbit_compactSpace (Model t) (a t.1) (ha t.1) (mu t.1) (rep t) (sq t)
  have hd : Continuous (dens t) :=
    SourceForm.continuous_orbitDensity hG (Model t) (C.presentation t.1) (rep t)
      (center t) (central t) (mu t.1) (sq t) (Q t)
  have hc := SourcePacket.continuous_coefficient hG (Model t) (C.presentation t.1) (d t.1)
    (rep t) (center t) (central t) (mu t.1) (sq t) Y g
  exact (BoundedContinuousFunction.mkOfCompact ⟨_, hd.mul hc⟩).integrable _

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal] in
/-- The packet density is bounded on the orbit. -/
theorem exists_norm_componentDensity_le (t : Theta) :
    ∃ B : ℝ, ∀ ω, ‖(dens t) ω‖ ≤ B := by
  let : CompactSpace (GlobalForm.OrbitPoint a ha mu t) :=
    SourcePacket.sourceOrbit_compactSpace (Model t) (a t.1) (ha t.1) (mu t.1) (rep t) (sq t)
  have hd : Continuous (dens t) :=
    SourceForm.continuous_orbitDensity hG (Model t) (C.presentation t.1) (rep t)
      (center t) (central t) (mu t.1) (sq t) (Q t)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  exact ⟨B, fun ω => hB ω (Set.mem_univ ω)⟩

/-- **The weak orbit form is linear.** If the orbit integrands of the weak constant terms at a
point `x` of the literal Levi are integrable for every section, then
`Y ↦ ∫_O μ(ω) (E^G_P Y_ω)^w_{P̄'}(x) dω` is a linear form on the sections. -/
theorem exists_weakOrbitForm (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    (t : Theta) (q : SemistandardSpectralIndex i) (x : levi q)
    (hint : ∀ Y : Sections t, Integrable (fun ω => (dens t) ω *
      oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x)
      (orbitMeasure t)) :
    ∃ Λ : Sections t →ₗ[ℂ] ℂ, ∀ Y, Λ Y = ∫ ω, (dens t) ω *
      oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x
        ∂(orbitMeasure t) := by
  have hP := fun (Y : Sections t) (ω : GlobalForm.OrbitPoint a ha mu t) =>
    hasDynamicConstantTerm_componentCoefficient C
      (Dynamic.inverseCocharacter (C.presentation q).hom) τ hτ t Y ω
  refine ⟨{ toFun := fun Y => ∫ ω, (dens t) ω *
      oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x
        ∂(orbitMeasure t)
            map_add' := ?_, map_smul' := ?_ }, fun Y => rfl⟩
  · intro Y₁ Y₂
    have e : ∀ ω, (dens t) ω * oppositeWeakConstantTerm (C.presentation q) τ
        (C.componentCoefficient t (Y₁ + Y₂) ω) x =
        (dens t) ω * oppositeWeakConstantTerm (C.presentation q) τ
          (C.componentCoefficient t Y₁ ω) x +
        (dens t) ω * oppositeWeakConstantTerm (C.presentation q) τ
          (C.componentCoefficient t Y₂ ω) x := by
      intro ω
      have hf : (⇑(C.componentCoefficient t (Y₁ + Y₂) ω) : rationalPoints G → ℂ) =
          ⇑(C.componentCoefficient t Y₁ ω) + ⇑(C.componentCoefficient t Y₂ ω) := by
        rw [map_add, Pi.add_apply, LocallyConstant.coe_add]
      rw [hf, oppositeWeakConstantTerm_add _ τ (hP Y₁ ω) (hP Y₂ ω), mul_add]
    simp only [e]
    exact integral_add (hint Y₁) (hint Y₂)
  · intro s Y
    have e : ∀ ω, (dens t) ω * oppositeWeakConstantTerm (C.presentation q) τ
        (C.componentCoefficient t (s • Y) ω) x =
        s * ((dens t) ω * oppositeWeakConstantTerm (C.presentation q) τ
          (C.componentCoefficient t Y ω) x) := by
      intro ω
      have hf : (⇑(C.componentCoefficient t (s • Y) ω) : rationalPoints G → ℂ) =
          s • ⇑(C.componentCoefficient t Y ω) := by
        rw [map_smul, Pi.smul_apply, LocallyConstant.coe_smul]
      rw [hf, oppositeWeakConstantTerm_smul _ τ (hP Y ω), mul_left_comm]
    simp only [e, RingHom.id_apply, smul_eq_mul, integral_const_mul]

private theorem weakIntegral_algebra (sm k vol P L I Dc Dm Db : ℂ)
    (key : vol * L = Dm * Db * I) (hm : sm * Dm = 1) (hcb : Dc * Db = 1) :
    k * I + sm * (k * (vol * (P - Dc * L))) = sm * (k * (vol * P)) := by
  linear_combination (-(sm * k * Dc)) * key - (k * I * Dc * Db) * hm - (k * I) * hcb

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "packet" => GlobalSynthesis.componentPacket hG a ha mu d C.presentation hindex Q
set_option hygiene false in
local notation "χq" => Dynamic.inverseCocharacter (C.presentation q).hom
set_option hygiene false in
local notation "bq" => presentationPoint (C.presentation q) τ
set_option hygiene false in
local notation "cq" => Jacquet.dynamicCocharPoint (Dynamic.inverseCocharacter (C.presentation q).hom) τ
set_option hygiene false in
local notation "Dq" => Jacquet.dynamicHalfModulus (Dynamic.inverseCocharacter (C.presentation q).hom)
set_option hygiene false in
local notation "ιq" => Subgroup.inclusion (levi_le_oppositeDynamicLevi (C.presentation q))
set_option hygiene false in
local notation "μU" => subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)
set_option hygiene false in
local notation "δq" => semistandardUnipotentModulus q
set_option hygiene false in
local notation "Htr" => {u : radical q | (u : rationalPoints G) ∈ H}
set_option hygiene false in
local notation "firstq" => componentFirstAction a ha mu d t
set_option hygiene false in
local notation "hfirstq" => componentFirstAction_isSmooth a ha mu d t
set_option hygiene false in
local notation "Tq" => Jacquet.compressedAction (componentFirstAction a ha mu d t)
  (componentFirstAction_isSmooth a ha mu d t) H hH
  ((presentationPoint (C.presentation q) τ : levi q) : rationalPoints G)
set_option hygiene false in
local notation "expandq" n:max => HaarModulus.normalizerConj (radical q)
  (Subgroup.inclusion (semistandardLeviPoints_le_normalizer_radicalPoints q)
    ((presentationPoint (C.presentation q) τ) ^ n)⁻¹)

/-- **Steps (3)–(5) of Waldspurger's proof of VI.4.1(ii).** Let `b = χ(τ)` contract a compact
open subgroup `H`, let `w = (1, m⁻¹) v` be fixed by `H` in the first factor, and let `T` be the
compressed action of `b` on the `H`-fixed vectors. Then the mass of the trace `H ∩ U'` times the
orbit integral of the weak constant terms of `Tⁿ w` at `b⁻ⁿ` equals
`δ_{Ū'}(m)^{1/2} δ_{Ū'}(bⁿ)^{1/2}` times the integral over the trace `H ∩ U'` of the pullback
`u ↦ e'(b⁻ⁿ u bⁿ)` of the weak integrand `e'`. Written as an integral of `e'` itself over the
expanded trace `b⁻ⁿ (H ∩ U') bⁿ`, the same quantity carries the extra factor `δ_{U'}(b)^n`
of the change of variables (p. 309). -/
theorem trace_mul_weakOrbitIntegral_eq (τ : Fˣ)
    (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) (t : Theta)
    (q : SemistandardSpectralIndex i) (v : Sections t) (m : levi q)
    (H : OpenSubgroup (rationalPoints G)) (hH : IsCompact (H : Set (rationalPoints G)))
    (hb : Jacquet.IsIwahoriContraction H (radical q) (levi q)
      (BruhatTits.DynamicUnipotentContainment.unipotentPoints χq)
      ((bq : levi q) : rationalPoints G))
    (hfix : (act t) (1, (m : rationalPoints G)⁻¹) v ∈ fixedVectors firstq H.toSubgroup)
    (hint : ∀ (Y : Sections t) (x : levi q), Integrable (fun ω => (dens t) ω *
      oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x)
        (orbitMeasure t))
    (n : ℕ) :
    ((μU).real Htr : ℂ) * ∫ ω, (dens t) ω * oppositeWeakConstantTerm (C.presentation q) τ
        (C.componentCoefficient t ((Tq ^ n) ⟨_, hfix⟩).val ω) ((bq ^ n)⁻¹) ∂(orbitMeasure t) =
      Dq (ιq m) * Dq (ιq bq ^ n) *
        ∫ u in Htr, commonLeviWeakIntegrand C hindex Q τ t q v m ((expandq n) u) ∂μU := by
  have := hG.smooth
  let : LocallyCompactSpace (radical q) := (isClosed_radical q).locallyCompactSpace
  obtain ⟨Λ, hΛ⟩ := exists_weakOrbitForm C hindex Q τ hτ t q ((bq ^ n)⁻¹) (fun Y => hint Y _)
  rw [← hΛ ((Tq ^ n) ⟨_, hfix⟩).val,
    ← integral_radicalTrace_mul_pow_eq firstq hfirstq (isClosed_radical q) hH hb μU n
      ⟨_, hfix⟩ Λ,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hg : (u : rationalPoints G) * (bq : rationalPoints G) ^ n =
      (bq : rationalPoints G) ^ n * (((expandq n) u : radical q) : rationalPoints G) := by
    rw [HaarModulus.normalizerConj_apply]
    simp only [Subgroup.coe_inclusion, Subgroup.coe_inv, Subgroup.coe_pow, inv_inv]
    group
  refine (hΛ _).trans (Eq.trans ?_ (integral_const_mul _ _))
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  refine (congrArg (fun z => (dens t) ω * z)
    (oppositeWeakConstantTerm_translate C τ hτ t q v m ω _ _ n hg)).trans ?_
  dsimp only
  ring

set_option maxHeartbeats 4000000 in
/-- **The common-Levi constant term as a weak-term integral, from its analytic inputs**
(Waldspurger, proof of VI.4.1(ii), steps (1)–(5)). The four inputs of
`RationalSemistandardWavePacketWeakIntegralInputs` imply `CommonLeviWeakIntegralStatement`. -/
theorem commonLeviWeakIntegralStatement_of_inputs
    (h1 : OppositeConstantTermThresholdStatement C hindex Q hK hPK ρ hi)
    (h2 : OppositePositiveConstantTermDecayStatement C hindex Q hK hPK ρ hi)
    (h3 : OppositeWeakConstantTermIntegrabilityStatement C hindex Q hK hPK ρ hi)
    (h4 : CommonLeviWeakIntegrabilityStatement C hindex Q hK hPK ρ hi) :
    CommonLeviWeakIntegralStatement C hindex Q hK hPK ρ hi := by
  intro hν hρ hsp hcomp hhaar hschw τ hτ t q hq v m
  have he := h4 hν hρ hsp hcomp hhaar hschw τ hτ t q hq v m
  refine ⟨he, ?_⟩
  have := hG.smooth
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  let : LocallyCompactSpace (radical q) := (isClosed_radical q).locallyCompactSpace
  -- The contraction basis of `a = χ(τ)`.
  have hlevi : levi q = Jacquet.dynamicLeviPoints (C.presentation q).hom := by
    change q.levi.carrier (Over.mk (𝟙 _)) = _
    rw [← (C.presentation q).levi_eq]
  have hrad : radical q =
      BruhatTits.DynamicUnipotentContainment.unipotentPoints (C.presentation q).hom := by
    change q.radical.carrier (Over.mk (𝟙 _)) = _
    rw [← (C.presentation q).radical_eq]
  have hbasis := Jacquet.hasOppositeIwahoriContractionBasis_cocharPoint
    (C.presentation q).hom τ hτ
  rw [← hlevi, ← hrad] at hbasis
  -- A level `H` fixing `(1, m⁻¹) v` in both factors and contracted by `a`.
  have hsm : IsSmooth (act t) := productInducedSmoothOrbitRepresentation_isSmooth
    (decomposition t.1) (isClosed_radical t.1) (Model t).normCharacters (rep t)
    (d t.1).compact (isClosed_parabolic t.1) (d t.1).isCompact (Model t).continuous_normCharacters
    (d t.1).projection_continuous (d t.1).factorization (Model t).unitaryCoordinates.toMulEquiv
    (Model t).unitaryCoordinates_hasLaurent
  obtain ⟨L, hL⟩ := hsm ((act t) (1, (m : rationalPoints G)⁻¹) v)
  have hO : IsOpen ({g : rationalPoints G | (g, (1 : rationalPoints G)) ∈ L} ∩
      {g : rationalPoints G | ((1 : rationalPoints G), g) ∈ L}) :=
    (L.isOpen.preimage (continuous_id.prodMk continuous_const)).inter
      (L.isOpen.preimage (continuous_const.prodMk continuous_id))
  have h1O : (1 : rationalPoints G) ∈ {g : rationalPoints G | (g, (1 : rationalPoints G)) ∈ L} ∩
      {g : rationalPoints G | ((1 : rationalPoints G), g) ∈ L} :=
    Set.mem_inter (show ((1 : rationalPoints G), (1 : rationalPoints G)) ∈ L from L.one_mem)
      (show ((1 : rationalPoints G), (1 : rationalPoints G)) ∈ L from L.one_mem)
  obtain ⟨H, hH, hHO, hb, -⟩ := hbasis _ hO h1O
  have hb' : Jacquet.IsIwahoriContraction H (radical q) (levi q)
      (BruhatTits.DynamicUnipotentContainment.unipotentPoints χq)
      ((bq : levi q) : rationalPoints G) := hb
  have hfix1 : (act t) (1, (m : rationalPoints G)⁻¹) v ∈ fixedVectors firstq H.toSubgroup := by
    intro k
    exact hL ⟨((k : rationalPoints G), 1), (hHO k.property).1⟩
  have hfix2 : ∀ h ∈ H, (act t) (1, h) ((act t) (1, (m : rationalPoints G)⁻¹) v) =
      (act t) (1, (m : rationalPoints G)⁻¹) v :=
    fun h hh => hL ⟨(1, h), (hHO hh).2⟩
  let w : fixedVectors firstq H.toSubgroup := ⟨(act t) (1, (m : rationalPoints G)⁻¹) v, hfix1⟩
  -- Steps (1)–(2): the radical truncation limit.
  have hint : Integrable (fun u : radical q => packet t v ((m : rationalPoints G) * u)) μU := by
    have h := integrable_semistandard_radical hG hi hν hK hPK hρ
      ((⟨packet t v, hschw t v⟩ :
        schwartzSubmodule (rationalXi hK hPK) (rationalHeight (F := F) ρ)) :
          RationalSchwartzSpace hK hPK ρ) q μU (m : rationalPoints G) 1
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    change packet t v ((m : rationalPoints G) * u * 1) = _
    rw [mul_one]
  have hlim : Tendsto (fun n : ℕ => ((NNReal.sqrt (δq m) : ℝ) : ℂ) *
      ((((δq bq : ℝ≥0) : ℝ) ^ n)⁻¹ • (((μU).real Htr : ℂ) *
        packet t ((Tq ^ n) w).val ((bq : rationalPoints G) ^ n)⁻¹))) atTop
      (𝓝 (constantTermInd μU δq (packet t v) 1 m)) :=
    rationalSemistandardWavePacketRadicalLimit hG a ha mu d C.presentation hindex Q t q H hH bq _
      hb' μU v m hfix1 hint
  -- The expanded traces of the weak integrand exhaust `U'`.
  have hW : Tendsto (fun n : ℕ => (((δq bq : ℝ≥0) : ℝ) ^ n)⁻¹ •
      ∫ u in Htr, commonLeviWeakIntegrand C hindex Q τ t q v m ((expandq n) u) ∂μU) atTop
      (𝓝 (∫ u, commonLeviWeakIntegrand C hindex Q τ t q v m u ∂μU)) :=
    tendsto_radicalIntegral_of_iwahoriContraction (isClosed_semistandardRadicalPoints q)
      (semistandardLeviPoints_le_normalizer_radicalPoints q) bq hb' μU he
  -- The compressed sections are fixed by `H` in both factors.
  have hψ1 : ∀ n : ℕ, ∀ h ∈ H, (act t) (h, 1) ((Tq ^ n) w).val = ((Tq ^ n) w).val :=
    fun n h hh => ((Tq ^ n) w).property ⟨h, hh⟩
  have hψ2 : ∀ n : ℕ, ∀ h ∈ H, (act t) (1, h) ((Tq ^ n) w).val = ((Tq ^ n) w).val := by
    intro n h hh
    refine compressedAction_pow_apply_of_commute firstq hfirstq H hH
      ((bq : levi q) : rationalPoints G) ((act t) (1, h)) (fun g Y => ?_) w (hfix2 h hh) n
    have hc : ((1 : rationalPoints G), h) * (g, 1) = (g, 1) * (1, h) := by
      simp only [Prod.mk_mul_mk, one_mul, mul_one]
    change ((act t) (1, h) * (act t) (g, 1)) Y = ((act t) (g, 1) * (act t) (1, h)) Y
    rw [← map_mul, ← map_mul, hc]
  -- Half-modulus identities.
  have hm : ((NNReal.sqrt (δq m) : ℝ) : ℂ) * Dq (ιq m) = 1 :=
    sqrt_unipotentModulus_mul_oppositeHalfModulus (C.presentation q) m
  have hcb : ∀ n : ℕ, Dq (cq ^ n) * Dq (ιq bq ^ n) = 1 :=
    oppositeHalfModulus_pow_mul_pow (C.presentation q) τ
  have hDc : ∀ n : ℕ, Dq (cq ^ n) = (((NNReal.sqrt (δq bq : ℝ≥0) : ℝ) : ℂ)) ^ n := fun n => by
    rw [dynamicHalfModulus_pow, oppositeHalfModulus_dynamicCocharPoint]
  -- Steps (3)–(5): the weak part of the truncated packet is the truncated weak integral.
  have hkey := trace_mul_weakOrbitIntegral_eq C hindex Q hK τ hτ t q v m H hH hb' hfix1
    (h3 hν hρ hsp hcomp hhaar hschw τ hτ t q)
  -- Waldspurger's bound (4): the non-weak part tends to `0`.
  obtain ⟨N1, hN1⟩ := h1 hν hρ hsp hcomp hhaar hschw τ hτ t q H hH
  obtain ⟨N2, A, r0, hr0, hr1, hN2⟩ :=
    h2 hν hρ hsp hcomp hhaar hschw τ hτ t q H hH hb' w hfix2
  obtain ⟨Bd, hBd⟩ := exists_norm_componentDensity_le C Q t
  have hDn : ∀ n : ℕ, ‖Dq (cq ^ n)‖ = ((NNReal.sqrt (δq bq : ℝ≥0) : ℝ)) ^ n := fun n => by
    rw [hDc n, norm_pow, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  have hE := tendsto_weakError_of_bound (orbitMeasure t) ((NNReal.sqrt (δq m) : ℝ) : ℂ)
    ((μU).real Htr : ℂ) (δq bq : ℝ≥0) (δq bq).ne_zero (fun n => Dq (cq ^ n)) hDn
    (fun n => packet t ((Tq ^ n) w).val ((bq : rationalPoints G) ^ n)⁻¹) (dens t)
    (fun n ω => C.componentCoefficient t ((Tq ^ n) w).val ω ((bq : rationalPoints G) ^ n)⁻¹)
    (fun n ω => oppositeWeakConstantTerm (C.presentation q) τ
      (C.componentCoefficient t ((Tq ^ n) w).val ω) ((bq ^ n)⁻¹))
    (fun n ω => oppositePositiveConstantTerm (C.presentation q) τ
      (C.componentCoefficient t ((Tq ^ n) w).val ω) (cq ^ n))
    Bd A r0 hr0 hr1 hBd (max N1 N2) (fun n => rfl)
    (fun n => componentOrbitIntegrable C hindex Q t ((Tq ^ n) w).val _)
    (fun n => h3 hν hρ hsp hcomp hhaar hschw τ hτ t q ((Tq ^ n) w).val _)
    (fun n hn ω => sub_weak_eq_positive_of_constantTerm (C.presentation q) τ _ n _
      (hN1 ((Tq ^ n) w).val (hψ1 n) (hψ2 n) ω n (le_of_max_le_left hn)))
    (fun n hn ω => hN2 n (le_of_max_le_right hn) ω)
  -- Conclusion: both limits agree.
  have hsum := hW.add hE
  rw [add_zero] at hsum
  refine tendsto_nhds_unique hlim (Tendsto.congr (fun n => ?_) hsum)
  simp only [Complex.real_smul]
  exact weakIntegral_algebra _ _ _ _ _ _ _ _ _ (hkey n) hm (hcb n)

end Coefficients

end RationalSemistandard.WavePacketPairing

end Langlands.HarishChandraSchwartz
