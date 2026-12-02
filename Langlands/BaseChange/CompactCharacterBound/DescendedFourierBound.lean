import Langlands.BaseChange.TwistedCharacter.CyclicDescendedDensityFromFourier
import Langlands.BaseChange.TwistedCharacter.LocalAlgebraCharacteristicHowe
import Langlands.HarmonicAnalysis.UnitConjugation.AdjointDiscriminantDegree
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialStraighteningFromConjugators
import Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundStatement
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.SmallExponentialConjugators
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # A weighted bound for the descended slice distribution near zero -/

noncomputable section

namespace Langlands.BaseChange.CompactCharacterBound

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis UnitConjugation Character
  Function Set Metric _root_.Topology
open Hecke.TestFunction (pullback)
open scoped SemidirectProduct _root_.Topology

section Additive

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [CompactOpenExhaustion X]
  (μ : Measure X) [μ.IsAddHaarMeasure] {e : X → X → ℂ} (he : IsSelfDualBicharacter e)

/-- Fourier restriction with an explicit density. If the Fourier transform of `D` agrees with
`S` on the tests invariant under the annihilator of `L`, and the Fourier transform of `S` is
given by `θ`, then on tests supported in `L` the distribution `D` is given by the reflected
function `c⁻¹ θ(-x)`, where `c > 0` is the Fourier inversion constant of `μ`. -/
theorem exists_fourierRestrictionDensity_reflect (L : AddSubgroup X) (D S : Distribution X)
    (hagree : ∀ g : SchwartzBruhat X, (∀ t ∈ he.annihilator (L : Set X), ∀ x, g (x + t) = g x) →
      D (bicharacterFourierSB μ he g) = S g)
    {θ : X → ℂ} (hS : ∀ g : SchwartzBruhat X, S (bicharacterFourierSB μ he g) = ∫ x, θ x * g x ∂μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : SchwartzBruhat X, support (f : X → ℂ) ⊆ L →
      D f = ∫ x, ((c : ℂ)⁻¹ * θ (-x)) * f x ∂μ := by
  obtain ⟨c, hc, hInv⟩ := exists_pos_bicharacterFourier_bicharacterFourier μ he
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  refine ⟨c, hc, fun f hf => ?_⟩
  let r := Hecke.TestFunction.pullback (Homeomorph.neg X) f
  have hr : support (r : X → ℂ) ⊆ L := by
    intro x hx
    have hnegx : -x ∈ L := hf (show f (-x) ≠ 0 from hx)
    change x ∈ L
    simpa only [neg_neg] using L.neg_mem hnegx
  let g := bicharacterFourierSB μ he r
  have hF : bicharacterFourierSB μ he g = (c : ℂ) • f := by
    apply Subtype.ext
    funext x
    change bicharacterFourier μ e (bicharacterFourier μ e (r : X → ℂ)) x = (c : ℂ) * f x
    rw [hInv _ r.property x]
    change (c : ℂ) * f (- -x) = _
    rw [neg_neg]
  have h := hagree g (bicharacterFourierSB_annihilatorInvariant μ he L r hr)
  rw [hF, map_smul, smul_eq_mul, show S g = _ from hS r] at h
  have hReflection : (∫ x, θ x * r x ∂μ) = ∫ x, θ (-x) * f x ∂μ := by
    rw [← integral_neg_eq_self (μ := μ) (f := fun x => θ x * r x)]
    apply integral_congr_ae
    filter_upwards [] with x
    change θ (-x) * f (- -x) = θ (-x) * f x
    rw [neg_neg]
  rw [hReflection] at h
  simp_rw [mul_assoc, integral_const_mul]
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]

end Additive

section Algebra

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]

omit [CharZero F] [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A]
  [MeasurableSpace A] [BorelSpace A] in
/-- The normalized absolute value of the discriminant `η` is even. -/
theorem residueNormalizedAbsoluteValue_adjointEta_neg (x : A) :
    LocalField.residueNormalizedAbsoluteValue F (adjointEta F (-x)) =
      LocalField.residueNormalizedAbsoluteValue F (adjointEta F x) := by
  have h := adjointEta_smul F (-1 : F) x
  rw [neg_one_smul] at h
  rw [h, map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul]

/-- The local Fourier step with Harish-Chandra's weighted bound. If a transform agrees on the
annihilator-invariant tests with a compact-conjugacy-supported invariant distribution, then
the bound of `LieAlgebraFourierBoundStatement` gives a density on the original subgroup whose
product with `|η|^{1/2}` is bounded on every compact set. -/
theorem exists_bounded_density_on_subgroup_of_fourierAgreement
    (hL : LieAlgebraFourierBoundStatement.{u, v})
    (ψ : UnitaryAdditiveCharacter F) {B : LinearMap.BilinForm F A} (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) (L : AddSubgroup A) {ω : Set A} (hω : IsCompact ω)
    (D S : Distribution A)
    (hS : letI := IsModuleTopology.isTopologicalRing F A; S ∈ invariantSupportedIn ω)
    (hAgree : ∀ g : SchwartzBruhat A,
      (∀ t ∈ (isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate).annihilator
        (L : Set A), ∀ x, g (x + t) = g x) →
      distributionFourier ψ hB.isSymm hB.nondegenerate μ D g = S g) :
    ∃ θ : A → ℂ, (∀ f : SchwartzBruhat A,
      support (f : A → ℂ) ⊆ L → D f = ∫ x, θ x * f x ∂μ.measure) ∧
      ∀ K : Set A, IsCompact K → ∃ C : ℝ, ∀ X ∈ K,
        ‖θ X‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F X)) ≤ C := by
  let := IsModuleTopology.isTopologicalAddGroup F A
  let := locallyCompactSpace_of_finiteDimensional F A
  let := secondCountableTopology_of_finiteDimensional F A
  let := compactOpenExhaustion_of_finiteDimensional F A
  obtain ⟨Θ, -, hrep, hbd⟩ := hL F A ψ B hB μ ω hω S hS
  obtain ⟨c, hc, hD⟩ := exists_fourierRestrictionDensity_reflect μ.measure
    (isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate) L D S hAgree hrep
  refine ⟨fun x => (c : ℂ)⁻¹ * Θ (-x), hD, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hbd ((fun x => -x) '' K) (hK.image continuous_neg)
  refine ⟨c⁻¹ * C, fun X hX => ?_⟩
  have h := hC (-X) ⟨X, hX, rfl⟩
  rw [residueNormalizedAbsoluteValue_adjointEta_neg] at h
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)

end Algebra

section Pointwise

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- A weighted bound for a density passes to a local value. Suppose `θ` represents `c • μ` on
the tests supported in an open set `N`, and `‖θ x‖ w x ≤ C` on `N` for a continuous nonnegative
weight `w`. Then `‖c‖ w x ≤ C` at every point of `N`. -/
theorem norm_mul_le_of_integral_eq_const_mul {θ : X → ℂ} {w : X → ℝ} (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) {N : Set X} (hN : IsOpen N) {C : ℝ}
    (hbd : ∀ x ∈ N, ‖θ x‖ * w x ≤ C) {c : ℂ}
    (hc : ∀ f : SchwartzBruhat X, support (f : X → ℂ) ⊆ N →
      ∫ x, θ x * f x ∂μ = c * ∫ x, f x ∂μ)
    {x₀ : X} (hx₀ : x₀ ∈ N) : ‖c‖ * w x₀ ≤ C := by
  by_contra hlt
  push Not at hlt
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (hw0 x₀)).trans (hbd x₀ hx₀)
  have hw₀ : 0 < w x₀ := by
    rcases (hw0 x₀).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hlt
      linarith
  have hCw : C / w x₀ < ‖c‖ := by
    rw [div_lt_iff₀ hw₀]
    linarith
  set b := (C / w x₀ + ‖c‖) / 2 with hb
  have hb₁ : b < ‖c‖ := by linarith
  have hb₂ : C < b * w x₀ := by
    have h : C / w x₀ < b := by linarith
    rwa [div_lt_iff₀ hw₀] at h
  have hb0 : 0 < b := by
    have := div_nonneg hC0 hw₀.le
    linarith
  let O := N ∩ {x | C < b * w x}
  have hO : IsOpen O := hN.inter (isOpen_lt continuous_const (continuous_const.mul hw))
  obtain ⟨K, hKc, hK, hx₀K, hKO⟩ :=
    JacquetLanglands.exists_isCompact_isClopen_subset hO ⟨hx₀, hb₂⟩
  have hθK : ∀ x ∈ K, ‖θ x‖ ≤ b := by
    intro x hx
    obtain ⟨hxN, hxb⟩ := hKO hx
    have h1 := hbd x hxN
    have hxb' : C < b * w x := hxb
    have hwx : 0 < w x := by
      by_contra h
      push Not at h
      have : b * w x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0.le h
      linarith
    by_contra h
    push Not at h
    have : b * w x < ‖θ x‖ * w x := mul_lt_mul_of_pos_right h hwx
    linarith
  let f := Hecke.TestFunction.characteristic hK hKc
  have hsupp : support (f : X → ℂ) = K := Hecke.TestFunction.support_characteristic hK hKc
  have h := hc f (hsupp ▸ fun x hx => (hKO hx).1)
  have hleft : ∫ x, θ x * f x ∂μ = ∫ x in K, θ x ∂μ := by
    rw [← integral_indicator hK.isOpen.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ K <;> simp [f, Hecke.TestFunction.characteristic_apply, hx]
  have hright : ∫ x, f x ∂μ = ((μ.real K : ℝ) : ℂ) := by
    change ∫ y, K.indicator (fun _ => (1 : ℂ)) y ∂μ = _
    rw [integral_indicator_const _ hK.isClosed.measurableSet]
    simp
  have hμK : 0 < μ.real K :=
    ENNReal.toReal_pos (hK.isOpen.measure_pos μ ⟨x₀, hx₀K⟩).ne' hKc.measure_lt_top.ne
  have hnorm := norm_setIntegral_le_of_norm_le_const (hKc.measure_lt_top (μ := μ)) hθK
  rw [← hleft, h, hright, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμK] at hnorm
  have := le_of_mul_le_mul_right hnorm hμK
  linarith

end Pointwise

section Chart

variable {X K : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  {i : K → X} (hi : IsOpenEmbedding i) (μ : Measure X)

/-- Integration of an extended chart test against the ambient measure is integration against
the pulled-back measure. -/
theorem integral_openEmbeddingTestExtension (g : SchwartzBruhat K) :
    (∫ x, openEmbeddingTestExtension hi g x ∂μ) = ∫ k, g k ∂(μ.comap i) := by
  calc
    _ = ∫ x in range i, openEmbeddingTestExtension hi g x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      exact openEmbeddingTestExtension_apply_of_not_mem hi g hx
    _ = _ := by
      rw [← hi.measurableEmbedding.map_comap, hi.measurableEmbedding.integral_map]
      simp only [openEmbeddingTestExtension_apply]

end Chart

/-- Harish-Chandra's weighted bound for the descended slice distribution near zero. In the
setting of the cyclic semisimple descent (`CyclicGLDescendedLocalDensityStatement`), for every
neighbourhood `V₀` of `0` in the centralizer `S` there are an open neighbourhood `Y ⊆ C` of
`0` and a constant `Cb` such that every `y ∈ Y` is `exp Z - 1` for some `Z ∈ V₀` and, whenever
the slice distribution `T₀` equals `c • ρ` near `y`, `‖c‖ |η_S(Z)|^{1/2} ≤ Cb`. -/
def CyclicGLDescendedLocalBoundStatement.{u, v, w} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [CommRing E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ)
    (hE : IsCyclicAlgebra σ l),
    haveI : NeZero l := ⟨hE.pos.ne'⟩
    haveI : Module.Finite F E := hE.1
    haveI := generalLinear_t2Space_of_finite F E n
    haveI := generalLinear_locallyCompactSpace_of_finite F E n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E n
    haveI := cyclicGLSemidirect_isTopologicalGroup σ hE.pow_eq_one n
    let Mat := Matrix (Fin n) (Fin n) E
    let G := GeneralLinear n E
    let H := CyclicGLSemidirect σ hE.pow_eq_one n
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    letI : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    letI : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → E))
    letI : NormedRing Mat := finiteAlgebraNormedRing F Mat
    letI : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
    letI : CompleteSpace Mat := FiniteDimensional.complete F Mat
    letI : MeasurableSpace G := borel G
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace H := borel H
    haveI : BorelSpace H := ⟨rfl⟩
    ∀ {W : Type w} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ H W) (hπ : IsAdmissible π), π.IsIrreducible →
      ∀ (s : H), IsCyclicGLSemisimple s → ∀ (ν : Measure H) [ν.IsHaarMeasure],
        let α := cyclicAdjointAlgEquiv s
        let S := adjointFixedAlgebra α
        let U := adjointConjugationDomain α
        let i : G →* H := SemidirectProduct.inl
        let hi : IsOpenEmbedding i := SemidirectProduct.isOpenEmbedding_inl _
        let μ := ν.comap (translatedCosetEmbedding i s)
        let D := translatedCosetDistribution i hi s (Character.distribution ν π hπ)
        letI : MeasurableSpace S := borel S
        ∀ (ρ : AdditiveHaarMeasure S) (P : SchwartzBruhat (G × U) →ₗ[ℂ] SchwartzBruhat G)
          (T : Distribution U) (T₀ : Distribution S) (C : Set S),
          IsClopen C → 0 ∈ C → C ⊆ U →
          SchwartzBruhat.IsTestPushforward (μ.prod (ρ.measure.comap Subtype.val)) μ
            (adjointConjugationOnUnits α) P →
          (letI : IsFiniteMeasureOnCompacts μ :=
              IsFiniteMeasureOnCompacts.comap' ν (isOpenEmbedding_translatedCoset i hi s).continuous
                (isOpenEmbedding_translatedCoset i hi s).measurableEmbedding
           D.comp P = Distribution.tensor (Distribution.ofMeasure μ) T) →
          UnitConjugation.IsConjugationInvariant T₀ → T₀ ∈ Distribution.supportedOn C →
          (∀ f : SchwartzBruhat U, support (f : U → ℂ) ⊆ Subtype.val ⁻¹' C →
            T₀ (SchwartzBruhat.extendZero (isOpen_adjointConjugationDomain α) f) = T f) →
          ∀ V₀ ∈ 𝓝 (0 : S), ∃ Y : Set S, IsOpen Y ∧ 0 ∈ Y ∧ Y ⊆ C ∧ ∃ Cb : ℝ,
            ∀ y ∈ Y, ∃ Z ∈ V₀, NormedSpace.exp Z - 1 = y ∧ ∀ c : ℂ,
              (∃ N : Set S, IsOpen N ∧ y ∈ N ∧ ∀ f : SchwartzBruhat S,
                support (f : S → ℂ) ⊆ N → T₀ f = c * ∫ x, f x ∂ρ.measure) →
              ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z)) ≤ Cb

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- `LieAlgebraFourierBoundStatement` gives the weighted bound for the descended slice
distribution. The proof follows `cyclicDescendedDensityFromFourier`, with Harish-Chandra's
weighted bound in place of local summability, and keeps track of the density through the
exponential chart. -/
theorem cyclicDescendedLocalBound.{u, v, w} (hL : LieAlgebraFourierBoundStatement.{u, v}) :
    CyclicGLDescendedLocalBoundStatement.{u, v, w} := by
  have hStraighten : UltrametricExponentialProductStraighteningStatement.{u, v} := by
    intro F _ _ _ A _ _ _ _
    exact exponentialStraighteningFromConjugators F A (smallExponentialConjugators F A)
  have hHowe := localAlgebraCharacteristicHoweData.{u, v}
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE Mat G H
  let : NeZero l := ⟨hE.pos.ne'⟩
  let : Module.Finite F E := hE.1
  let : IsReduced E := hE.2.2.1
  let : IsArtinianRing E := IsArtinianRing.of_finite F E
  let : IsSemisimpleRing E := IsArtinianRing.isSemisimpleRing_of_isReduced E
  let : T2Space (GeneralLinear n E) := generalLinear_t2Space_of_finite F E n
  let : LocallyCompactSpace (GeneralLinear n E) := generalLinear_locallyCompactSpace_of_finite F E n
  let : TotallyDisconnectedSpace (GeneralLinear n E) :=
    generalLinear_totallyDisconnectedSpace_of_finite F E n
  let := cyclicGLSemidirect_isTopologicalGroup σ hE.pow_eq_one n
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → E))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : CompleteSpace Mat := FiniteDimensional.complete F Mat
  let : IsUltrametricDist Mat := finiteAlgebraNormedRing_ultrametric F Mat
  let : SecondCountableTopology E := (finiteAlgebraTopology F E).2.2
  let : SecondCountableTopology Mat := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → E))
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  intro W _ _ π hπ hirr s hs ν hν α S U i hi μ D
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : MeasurableSpace Sˣ := borel Sˣ
  let : BorelSpace Sˣ := ⟨rfl⟩
  let : ProperSpace S := FiniteDimensional.proper F S
  let : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : Mat => x ∈ S)
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let : CompactOpenExhaustion S := compactOpenExhaustion_of_finiteDimensional F S
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  have hα : Module.End.IsSemisimple α.toLinearMap := hs
  let : IsSemisimpleRing S := isSemisimpleRing_adjointFixedAlgebra α hα
  intro ρ P T T₀ C hC h₀ hCU hP hT hInv _ hAgree
  let : ρ.measure.IsAddHaarMeasure := ρ.isAddHaar
  obtain ⟨Dexp, hDInv, hChart, r₀, hr₀, hChart₀⟩ :=
    adjointExponentialCutoff α C T₀ T hC h₀ hCU hInv hAgree (invariantExponentialDomain F S)
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter F
  obtain ⟨d, hd⟩ := NormedField.exists_one_lt_norm F
  let B := adjointFixedTracePairing α
  have hB : IsInvariantPairing B :=
    ⟨adjointFixedTracePairing_isSymm α, adjointFixedTracePairing_nondegenerate α hα,
      adjointFixedTracePairing_conjugation α⟩
  let he := isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate
  obtain ⟨hUnit, hFin⟩ := hHowe F S
  obtain ⟨δ, hδ, hCut⟩ := characteristicHoweRestriction (A := S) d hUnit hFin hd
  let V := characteristicCone (A := S) F δ
  obtain ⟨ε, hε, hVan⟩ := cyclicDescendedFourierVanishing F E σ l n hE
    (hStraighten F Mat) π hπ hirr s hs ν (hStraighten F S) ρ P T hP hT Dexp hDInv hChart ψ d hd V
    (isOpen_characteristicCone δ) (nilpotentAnnulus_subset_characteristicCone hd hδ) he
  have hUo : IsOpen U := isOpen_adjointConjugationDomain α
  have hU₀ : (0 : S) ∈ U := hCU h₀
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hU₀)
  let t := min (r / 2) (min (1 / 2 : ℝ) ε)
  have ht : 0 < t := lt_min (half_pos hr) (lt_min (by norm_num) hε)
  have ht₁ : t < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have htU : closedBall (0 : S) t ⊆ U :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))).trans hrU
  let L := (IsUltrametricDist.closedBall_openAddSubgroup S ht).toAddSubgroup
  let L' := he.annihilator (L : Set S)
  have hLo : IsOpen (L : Set S) := IsUltrametricDist.isOpen_closedBall _ ht.ne'
  have hLc : IsCompact (L : Set S) := isCompact_closedBall _ _
  have hL'o : IsOpen (L' : Set S) := he.isOpen_annihilator hLc
  have hL'c : IsCompact (L' : Set S) := he.isCompact_annihilator_compactOpen L hLo hLc
  let Df := (bicharacterFourierSB ρ.measure he).dualMap Dexp
  have hPair (k : Sˣ) (x y : S) : pairingCharacter ψ B (conjugationHomeomorph k x)
      (conjugationHomeomorph k y) = pairingCharacter ψ B x y :=
    congrArg (fun z : F => ψ.complex z) (hB.conj_invariant k x y)
  have hDf : IsConjugationInvariant Df :=
    fourierConjugation ρ.measure he Dexp (pairingHaarPreservation B ρ.measure hB) hPair hDInv
  have hLf : ∃ b > 0, ∀ x : S, b < ‖x‖ → x ∉ V → Df (latticeCosetTest L' hL'o hL'c x) = 0 := by
    obtain ⟨b, hb, hBnd⟩ := hVan t ht ht₁ ((min_le_right _ _).trans (min_le_right _ _)) htU
    refine ⟨b, hb, fun x hx hxV => hBnd x hx ?_⟩
    rintro ⟨a, ha, hax⟩
    exact hxV ((smul_mem_characteristicCone_iff δ ha x).mp hax)
  obtain ⟨M, hMo, hMc, _, ω, Dsmall, hω, hDsmall, hEq⟩ := hCut L' hL'o hL'c Df hDf hLf
  let J := he.annihilator (M : Set S)
  have hJo : IsOpen (J : Set S) := he.isOpen_annihilator hMc
  have hJM : he.annihilator (J : Set S) = M := compactOpenDoubleAnnihilator he M ρ.measure hMo hMc
  obtain ⟨θ, hDens, hθbd⟩ := exists_bounded_density_on_subgroup_of_fourierAgreement hL ψ hB ρ J hω
    Dexp Dsmall hDsmall (by
      intro g hg
      have hgM : g ∈ latticeInvariantTests M := by
        change ∀ a ∈ M, ∀ x, g (x + a) = g x
        simpa only [hJM] using hg
      change Df g = Dsmall g
      exact congrArg (fun f : Module.Dual ℂ (latticeInvariantTests M) => f ⟨g, hgM⟩) hEq.symm)
  intro V₀ hV₀
  have hCo : IsOpen C := hC.isOpen
  obtain ⟨r₁, hr₁, hrB⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hJo.mem_nhds J.zero_mem) (hCo.mem_nhds h₀)) hV₀)
  obtain ⟨rE, hrE, hEcong⟩ := exponentialCongruenceHaar (F := F) (A := S)
  let q := min (r₁ / 2) (min (1 / 2 : ℝ) (min r₀ rE))
  have hq : 0 < q := lt_min (half_pos hr₁) (lt_min (by norm_num) (lt_min hr₀ hrE))
  have hq₁ : q < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hqB : closedBall (0 : S) q ⊆ ((J : Set S) ∩ C) ∩ V₀ :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))).trans hrB
  have hqC : closedBall (0 : S) q ⊆ C := fun x hx => (hqB hx).1.2
  have hqU : closedBall (0 : S) q ⊆ U := hqC.trans hCU
  have hqJ : closedBall (0 : S) q ⊆ (J : Set S) := fun x hx => (hqB hx).1.1
  have hqV : closedBall (0 : S) q ⊆ V₀ := fun x hx => (hqB hx).2
  have hqr : q ≤ min r₀ rE := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Ξ, hΞ, hHaar⟩ := hEcong q hq hq₁ (hqr.trans (min_le_right _ _))
  let K := normUnitCongruence (R := S) hq.le hq₁
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence hq.le hq₁)
  let b := adjointNormSlice α hq hq₁ hqU
  let j : K → S := (Subtype.val : U → S) ∘ b
  have hj : IsOpenEmbedding j :=
    hUo.isOpenEmbedding_subtypeVal.comp (isOpenEmbedding_adjointNormSlice α hq hq₁ hqU)
  have hMeasure : MeasurePreserving Ξ (ρ.measure.comap (Subtype.val : closedBall (0 : S) q → S))
      (ρ.measure.comap j) := (hHaar ρ.measure).2
  have hBo : IsOpen (closedBall (0 : S) q) := IsUltrametricDist.isOpen_closedBall _ hq.ne'
  have hCompare := hChart₀ q hq hq₁ (hqr.trans (min_le_left _ _)) hqU Ξ hΞ
  let v : closedBall (0 : S) q → S := Subtype.val
  let ι : K → S := v ∘ Ξ.symm
  have hι : IsOpenEmbedding ι := hBo.isOpenEmbedding_subtypeVal.comp Ξ.symm.isOpenEmbedding
  have hComap : ρ.measure.comap ι = ρ.measure.comap j := by
    have hv := hBo.isOpenEmbedding_subtypeVal.measurableEmbedding
    have he := Ξ.symm.toMeasurableEquiv.measurableEmbedding
    change ρ.measure.comap (v ∘ Ξ.symm) = ρ.measure.comap j
    rw [← Measure.comap_comap (f := Ξ.symm) (g := v) (fun _ hs => he.measurableSet_image.mpr hs)
      hv.injective (fun _ hs => hv.measurableSet_image.mpr hs)]
    change (ρ.measure.comap v).comap Ξ.toMeasurableEquiv.symm = ρ.measure.comap j
    rw [Ξ.toMeasurableEquiv.comap_symm]
    exact hMeasure.map_eq
  have hjι (k : K) : NormedSpace.exp (ι k) - 1 = j k := by
    have h := hΞ (Ξ.symm k)
    rw [Ξ.apply_symm_apply] at h
    change NormedSpace.exp ((Ξ.symm k : closedBall (0 : S) q) : S) - 1 = ((k : Sˣ) : S) - 1
    rw [← h]
  have hιB (k : K) : ι k ∈ closedBall (0 : S) q := (Ξ.symm k).property
  have hjB (k : K) : j k ∈ closedBall (0 : S) q := by
    rw [mem_closedBall, dist_zero_right]
    exact k.property
  obtain ⟨Cb, hCb⟩ := hθbd (closedBall (0 : S) q) (isCompact_closedBall _ _)
  have hw : Continuous fun Z : S =>
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z)) :=
    Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      (continuous_adjointEta F S))
  refine ⟨range j, hj.isOpen_range, ⟨1, ?_⟩, ?_, Cb, ?_⟩
  · change (1 : S) - 1 = 0
    exact sub_self _
  · rintro _ ⟨k, rfl⟩
    exact hqC (hjB k)
  rintro _ ⟨k, rfl⟩
  refine ⟨ι k, hqV (hιB k), hjι k, ?_⟩
  rintro c ⟨N, hN, hkN, hT₀N⟩
  let N' := ι '' (j ⁻¹' N)
  have hN' : IsOpen N' := hι.isOpenMap _ (hN.preimage hj.continuous)
  have hιC : IsCompact (range ι) := isCompact_range hι.continuous
  refine norm_mul_le_of_integral_eq_const_mul ρ.measure hw (fun _ => Real.sqrt_nonneg _) hN'
    (θ := θ) (C := Cb) ?_ ?_ ⟨k, hkN, rfl⟩
  · rintro _ ⟨k', -, rfl⟩
    exact hCb _ (hιB k')
  intro f hf
  have hfι : support (f : S → ℂ) ⊆ range ι := hf.trans (image_subset_range _ _)
  have hfJ : support (f : S → ℂ) ⊆ (J : Set S) := by
    rintro x hx
    obtain ⟨k', rfl⟩ := hfι hx
    exact hqJ (hιB k')
  rw [← hDens f hfJ]
  let g := pullback hι.isEmbedding.toHomeomorph (SchwartzBruhat.restrictClosed hιC.isClosed f)
  have hg : openEmbeddingTestExtension hι g = f := by
    apply Hecke.TestFunction.ext
    intro y
    by_cases hy : y ∈ range ι
    · obtain ⟨k', rfl⟩ := hy
      rw [openEmbeddingTestExtension_apply]
      rfl
    · rw [openEmbeddingTestExtension_apply_of_not_mem hι g hy]
      exact (notMem_support.mp (fun h => hy (hfι h))).symm
  have hgk (k' : K) : g k' = f (ι k') := rfl
  have hgN : support (openEmbeddingTestExtension hj g : S → ℂ) ⊆ N := by
    intro y hy
    by_cases hyr : y ∈ range j
    · obtain ⟨k', rfl⟩ := hyr
      have hy' : openEmbeddingTestExtension hj g (j k') ≠ 0 := hy
      rw [openEmbeddingTestExtension_apply, hgk] at hy'
      obtain ⟨k'', hk'', hk''eq⟩ := hf hy'
      rw [← hι.injective hk''eq]
      exact hk''
    · exact absurd (openEmbeddingTestExtension_apply_of_not_mem hj g hyr) hy
  rw [← hg, hCompare g, hT₀N _ hgN, integral_openEmbeddingTestExtension hj,
    integral_openEmbeddingTestExtension hι, hComap]

end Langlands.BaseChange.CompactCharacterBound
