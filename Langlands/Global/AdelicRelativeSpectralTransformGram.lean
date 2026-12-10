import Langlands.Global.AdelicRelativeSpectralTransformLift
import Langlands.Global.AdelicRelativeSpectralTransformPlancherel
import Langlands.Global.AdelicEisensteinAmbientShiftProof
import Langlands.Global.AdelicEisensteinRegularParameterProof
import Langlands.Global.AdelicWavePacketAmbientLiftStatement
import Langlands.Global.AdelicWavePacketProductPairing
import Langlands.Global.AdelicRelativeWavePacketDescentProof
import Langlands.Global.AdelicRelativeWavePacketOrthogonalityReduction
import Langlands.Global.AdelicParabolicSpectrum

/-! # The transform of a lifted family and the Gram identity on `[G]` -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic RestrictionSplitCentre

section Pairing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {nG : ℕ}
  (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) {b : (Fin nG → ℝ) → ℂ}

/-- A square-integrable function on `G(F) \ G(𝔸)` that is the quotient lift by the profile of a
nonzero smooth compactly supported `b` of a function `f` on `[G]` has `f` square integrable. -/
theorem memLp_of_ambientProfileQuotientLift (hbs : ContDiff ℝ (⊤ : ℕ∞) b)
    (hbc : HasCompactSupport b) (hb0 : b ≠ 0)
    (Fq : Lp ℂ 2 (rationalQuotientHaarMeasure F G)) {f : CanonicalQuotient F G → ℂ}
    (hf : ⇑Fq =ᵐ[rationalQuotientHaarMeasure F G] ambientProfileQuotientLift hG eG b f) :
    MemLp f 2 (canonicalMeasure F G) :=
  ((wavePacketProductPairing F G hG eG b hbs hbc hb0).2.2.1 f).1 ((Lp.memLp Fq).ae_eq hf)

/-- The inner product of quotient lifts is the square integral of the profile over `A_G` times
the inner product on `[G]`. -/
theorem inner_of_ambientProfileQuotientLift (hbs : ContDiff ℝ (⊤ : ℕ∞) b)
    (hbc : HasCompactSupport b) (hb0 : b ≠ 0)
    {F₁ F₂ : Lp ℂ 2 (rationalQuotientHaarMeasure F G)} {f₁ f₂ : CanonicalQuotient F G → ℂ}
    (hf₁ : MemLp f₁ 2 (canonicalMeasure F G)) (hf₂ : MemLp f₂ 2 (canonicalMeasure F G))
    (h₁ : ⇑F₁ =ᵐ[rationalQuotientHaarMeasure F G] ambientProfileQuotientLift hG eG b f₁)
    (h₂ : ⇑F₂ =ᵐ[rationalQuotientHaarMeasure F G] ambientProfileQuotientLift hG eG b f₂) :
    inner ℂ F₁ F₂ =
      ((∫ a : canonicalSubgroup F G, ‖ambientWavePacketProfile eG b a.val‖ ^ 2
        ∂(positiveCentreHaarMeasure F G hG) : ℝ) : ℂ) * inner ℂ (hf₁.toLp f₁) (hf₂.toLp f₂) := by
  obtain ⟨-, -, -, hpair⟩ := wavePacketProductPairing F G hG eG b hbs hbc hb0
  rw [L2.inner_def, L2.inner_def]
  have hl : ∫ q, inner ℂ (F₁ q) (F₂ q) ∂(rationalQuotientHaarMeasure F G) =
      ∫ q, ambientProfileQuotientLift hG eG b f₂ q *
        (starRingEnd ℂ) (ambientProfileQuotientLift hG eG b f₁ q)
        ∂(rationalQuotientHaarMeasure F G) := by
    refine integral_congr_ae ?_
    filter_upwards [h₁, h₂] with q hq1 hq2
    rw [hq1, hq2, RCLike.inner_apply, mul_comm]
  have hr : ∫ q, inner ℂ ((hf₁.toLp f₁ : Lp ℂ 2 (canonicalMeasure F G)) q)
      ((hf₂.toLp f₂ : Lp ℂ 2 (canonicalMeasure F G)) q) ∂(canonicalMeasure F G) =
      ∫ q, f₂ q * (starRingEnd ℂ) (f₁ q) ∂(canonicalMeasure F G) := by
    refine integral_congr_ae ?_
    filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp] with q hq1 hq2
    rw [hq1, hq2, RCLike.inner_apply, mul_comm]
  rw [hl, hr]
  exact hpair f₂ f₁ hf₂ hf₁

/-- **Gram identities descend from quotient lifts.** Let `IsSplitCentreChart hG eG κ` hold and
let `b` be nonzero, smooth and compactly supported. If `F₁`, `F₂` are the quotient lifts by the
profile of `b` of `κ⁻¹ f₁`, `κ⁻¹ f₂`, and `⟪F₁, F₂⟫ = (∫ ‖b‖² d(κ⁻¹ λ)) w`, then `f₁` is square
integrable on `[G]` and `∫ conj f₁ · f₂ = w`: the pairing of quotient lifts contributes the
factor `∫_{A_G} ‖B‖² = κ ∫ ‖b‖² dλ`. -/
theorem gram_of_ambientProfileQuotientLift {κ : ℝ≥0} (hsplit : IsSplitCentreChart hG eG κ)
    (hbs : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) (hb0 : b ≠ 0)
    {F₁ F₂ : Lp ℂ 2 (rationalQuotientHaarMeasure F G)} {f₁ f₂ : CanonicalQuotient F G → ℂ}
    (h₁ : ⇑F₁ =ᵐ[rationalQuotientHaarMeasure F G]
      ambientProfileQuotientLift hG eG b (fun y => ((κ : ℝ) : ℂ)⁻¹ * f₁ y))
    (h₂ : ⇑F₂ =ᵐ[rationalQuotientHaarMeasure F G]
      ambientProfileQuotientLift hG eG b (fun y => ((κ : ℝ) : ℂ)⁻¹ * f₂ y))
    {w : ℂ} (hF : inner ℂ F₁ F₂ =
      ((∫ z, ‖b z‖ ^ 2 ∂(((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG) : ℝ) : ℂ) * w) :
    MemLp f₁ 2 (canonicalMeasure F G) ∧
      ∫ y, (starRingEnd ℂ) (f₁ y) * f₂ y ∂(canonicalMeasure F G) = w := by
  have hm₁ := memLp_of_ambientProfileQuotientLift hG eG hbs hbc hb0 F₁ h₁
  have hm₂ := memLp_of_ambientProfileQuotientLift hG eG hbs hbc hb0 F₂ h₂
  have hc : 0 < ∫ a : canonicalSubgroup F G, ‖ambientWavePacketProfile eG b a.val‖ ^ 2
      ∂(positiveCentreHaarMeasure F G hG) := (wavePacketProductPairing F G hG eG b hbs hbc hb0).1
  rw [integral_norm_sq_ambientWavePacketProfile hG eG κ hsplit b hbs hbc] at hc
  set S := ∫ z, ‖b z‖ ^ 2 ∂(spectralMeasure nG) with hSdef
  have hκS : (κ : ℝ) * S ≠ 0 := hc.ne'
  have hκ : ((κ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hκS
  have hS : (S : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hκS
  have hθ₁ : MemLp f₁ 2 (canonicalMeasure F G) :=
    (hm₁.const_mul ((κ : ℝ) : ℂ)).ae_eq
      (Filter.Eventually.of_forall fun y => mul_inv_cancel_left₀ hκ (f₁ y))
  refine ⟨hθ₁, ?_⟩
  have hinner := inner_of_ambientProfileQuotientLift hG eG hbs hbc hb0 hm₁ hm₂ h₁ h₂
  rw [hF, integral_norm_sq_ambientWavePacketProfile hG eG κ hsplit b hbs hbc, L2.inner_def,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.coe_toReal, smul_eq_mul] at hinner
  have hX : ∫ q, inner ℂ ((hm₁.toLp _ : Lp ℂ 2 (canonicalMeasure F G)) q)
      ((hm₂.toLp _ : Lp ℂ 2 (canonicalMeasure F G)) q) ∂(canonicalMeasure F G) =
      (((κ : ℝ) : ℂ)⁻¹ * ((κ : ℝ) : ℂ)⁻¹) *
        ∫ y, (starRingEnd ℂ) (f₁ y) * f₂ y ∂(canonicalMeasure F G) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hm₁.coeFn_toLp, hm₂.coeFn_toLp] with q hq1 hq2
    rw [hq1, hq2, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
    ring
  rw [hX, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv] at hinner
  have hκinv : ((κ : ℝ) : ℂ) * ((κ : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hκ
  refine mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hκ) hS) ?_
  linear_combination (-1 : ℂ) * hinner -
    (((κ : ℝ) : ℂ)⁻¹ * (S : ℂ) *
      ∫ y, (starRingEnd ℂ) (f₁ y) * f₂ y ∂(canonicalMeasure F G)) * hκinv

/-- `gram_of_ambientProfileQuotientLift` for any measure equal to the quotient Haar measure on
`G(F) \ G(𝔸)` (for instance the discrete quotient measure used by Arthur's transform). -/
theorem gram_of_ambientProfileQuotientLift_of_eq {κ : ℝ≥0} (hsplit : IsSplitCentreChart hG eG κ)
    (hbs : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) (hb0 : b ≠ 0)
    {ν : Measure (RationalQuotient F G)} (hν : ν = rationalQuotientHaarMeasure F G)
    {F₁ F₂ : Lp ℂ 2 ν} {f₁ f₂ : CanonicalQuotient F G → ℂ}
    (h₁ : ⇑F₁ =ᵐ[ν] ambientProfileQuotientLift hG eG b (fun y => ((κ : ℝ) : ℂ)⁻¹ * f₁ y))
    (h₂ : ⇑F₂ =ᵐ[ν] ambientProfileQuotientLift hG eG b (fun y => ((κ : ℝ) : ℂ)⁻¹ * f₂ y))
    {w : ℂ} (hF : inner ℂ F₁ F₂ =
      ((∫ z, ‖b z‖ ^ 2 ∂(((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG) : ℝ) : ℂ) * w) :
    MemLp f₁ 2 (canonicalMeasure F G) ∧
      ∫ y, (starRingEnd ℂ) (f₁ y) * f₂ y ∂(canonicalMeasure F G) = w := by
  subst hν
  exact gram_of_ambientProfileQuotientLift hG eG hsplit hbs hbc hb0 h₁ h₂ hF

end Pairing

section Integral

/-- **The transform of a lifted family, one parabolic.** In adapted charts, the integral over
`i𝔞_P^*` of `∑ j, c j(y) b(z) E_j(i e(x))`, `x = e⁻¹(er y + p^*(eG z))`, is the ambient profile of
`b` times the integral over `i(𝔞_M^G)^*` of `∑ j, c j(y) E_j(i er(y))`. -/
theorem integral_relativeChartInverse_coefficients
    {F : Type} [Field F] [NumberField F]
    {G P M : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
    {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact p K) {nG m n k : ℕ}
    {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G}
    {er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p}
    {e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P}
    (hchart : IsRelativeParameterChart p eG er e)
    (b : (Fin nG → ℝ) → ℂ) (c : Fin k → (Fin m → ℝ) → ℂ)
    (v : Fin k → AdelicGroupPoints F G → ℂ)
    (E : Fin k → ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ)
    (D : Set (ComplexCharacterParameter F P))
    (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ j g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) D)
    (hreg : ∀ j, ∃ R, ∀ lam, r.IsRegularParameter hA hT R lam →
      E j lam = hK.eisensteinSeries (v j) lam)
    (g : AdelicGroupPoints F G) :
    ∫ x, ∑ j, c j (relativeChartInverse r hG eG er e x).1 *
        b (relativeChartInverse r hG eG er e x).2 * E j (imaginaryParameter F P (e x)) g
        ∂(spectralMeasure n) =
      ambientWavePacketProfile eG b g *
        ∫ y, ∑ j, c j y * E j (imaginaryParameter F P (er y : RealCharacterParameter F P)) g
          ∂(spectralMeasure m) := by
  have h1 : MeasurePreserving (relativeChart r hG eG er e)
      ((spectralMeasure m).prod (spectralMeasure nG)) (spectralMeasure n) :=
    measurePreserving_spectralMeasure_prod_of_linearEquiv _
      (IsRelativeParameterChart.measurePreserving_relativeChart r hG hchart)
  rw [← h1.integral_comp
    (relativeChart r hG eG er e).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding]
  have hshift (j : Fin k) (q : (Fin m → ℝ) × (Fin nG → ℝ)) :
      E j (imaginaryParameter F P (e (relativeChart r hG eG er e q))) g =
        parameterPower F G (imaginaryParameter F G (eG q.2)) g *
          E j (imaginaryParameter F P (er q.1 : RealCharacterParameter F P)) g := by
    have he : e (relativeChart r hG eG er e q) =
        relativeAmbientParameterEquiv r hG (er q.1, eG q.2) :=
      LinearEquiv.apply_symm_apply _ _
    rw [he, imaginaryParameter_relativeAmbientParameterEquiv]
    refine eisensteinContinuationAmbientShift_of_regularParameter eisensteinRegularParameter.{0}
      F G P M A p l a r hA hT hG K hK (v j) g (fun lam => E j lam g) D (hE j g) ?_ _
      (parameterRealPart_imaginaryParameter _) _ (hD (Set.mem_range_self _)) ?_
    · obtain ⟨R, hR⟩ := hreg j
      exact ⟨R, fun lam _ h => congrFun (hR lam h) g⟩
    · rw [← imaginaryParameter_relativeAmbientParameterEquiv r hG]
      exact hD (Set.mem_range_self _)
  have hf : (fun q : (Fin m → ℝ) × (Fin nG → ℝ) =>
      ∑ j, c j (relativeChartInverse r hG eG er e (relativeChart r hG eG er e q)).1 *
        b (relativeChartInverse r hG eG er e (relativeChart r hG eG er e q)).2 *
        E j (imaginaryParameter F P (e (relativeChart r hG eG er e q))) g) =
      fun q => (∑ j, c j q.1 * E j (imaginaryParameter F P (er q.1 : RealCharacterParameter F P))
        g) * (b q.2 * parameterPower F G (imaginaryParameter F G (eG q.2)) g) := by
    funext q
    simp only [relativeChartInverse_relativeChart, hshift, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hf, integral_prod_mul
    (fun y => ∑ j, c j y * E j (imaginaryParameter F P (er y : RealCharacterParameter F P)) g)
    (fun z => b z * parameterPower F G (imaginaryParameter F G (eG z)) g), mul_comm]
  rfl

end Integral

section Family

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {I : Type} [Fintype I] {P M U : I → GroupScheme (Spec (CommRingCat.of F))}
  {A : I → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  [∀ i, IsAffine (U i).X.left]
  {p : ∀ i, P i ⟶ G} [∀ i, IsClosedImmersion (p i).hom.hom.left] (iU : ∀ i, U i ⟶ P i)
  {l : ∀ i, M i ⟶ P i} {a : ∀ i, (A i).toGrp ⟶ M i}
  (r : ∀ i, ParabolicRootPresentation (p i) (l i) (a i))
  [∀ i, Mono (r i).data.i.hom.hom.left] [∀ i, Fintype (relativeWeylGroup (r i).data.i)]
  [∀ i, Mono (CommGroupScheme.groupHom (r i).data.f).hom.hom.left]
  (hA : ∀ i, IsSplitTorus (A i).toGrp) (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp)
  (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : ∀ i, IsIwasawaCompact (p i) K)

omit [∀ i, IsAffine (U i).X.left] in
/-- **The transform of a lifted family.** For adapted charts and `κ ≠ 0`, the sum over `i` of
`n_i⁻¹ ∫ ∑ j, c i j(y) b(z) E_{ij}(i e_i(x)) dx` over `i𝔞_{P i}^*` is the ambient profile of `b`
times `κ⁻¹ θ(g)`, where `θ(g) = ∑ i, n_i⁻¹ ∫ ∑ j, c i j(y) E_{ij}(i er_i(y))(g) dλ` with
`dλ = κ • spectralMeasure`. -/
theorem sum_integral_relativeChartInverse_coefficients {nG : ℕ} {m n : I → ℕ}
    {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G}
    {er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i)}
    {e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)}
    (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i)) (nP : I → ℕ) {κ : ℝ≥0}
    (hκ : κ ≠ 0) (b : (Fin nG → ℝ) → ℂ) {k : I → ℕ}
    (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
    (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
    (D : ∀ i, Set (ComplexCharacterParameter F (P i)))
    (hD : ∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i)
    (hE : ∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i))
    (hreg : ∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
      E i j lam = (hK i).eisensteinSeries (v i j) lam) (g : AdelicGroupPoints F G) :
    ∑ i, ((nP i : ℂ))⁻¹ * ∫ x, ∑ j, (c i j (relativeChartInverse (r i) hG eG (er i) (e i) x).1 *
        b (relativeChartInverse (r i) hG eG (er i) (e i) x).2) *
          E i j (imaginaryParameter F (P i) (e i x)) g ∂(spectralMeasure (n i)) =
      ambientWavePacketProfile eG b g * (((κ : ℝ) : ℂ)⁻¹ * ∑ i, ((nP i : ℂ))⁻¹ *
        ∫ x, ∑ j, c i j x *
          E i j (imaginaryParameter F (P i) (er i x : RealCharacterParameter F (P i))) g
          ∂((κ : ℝ≥0∞) • spectralMeasure (m i))) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul,
    integral_relativeChartInverse_coefficients (r i) (hA i) (hT i) hG (hK i) (hchart i) b (c i)
      (v i) (E i) (D i) (hD i) (hE i) (hreg i) g]
  have hκ' : ((κ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hκ
  field_simp

include hG in
/-- **Descent of the transform.** The function
`θ(g) = ∑ i, n_i⁻¹ ∫ ∑ j, c i j(y) E_{ij}(i er_i(y))(g) dλ`
of a smooth compactly supported family is invariant under `A_G G(F)`: it agrees with its value at
the chosen representative of the class of `g` in `[G]`. -/
theorem relativeTransformSum_descent
    (hU : ∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i)) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) {m : I → ℕ}
    (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i))
    (nP : I → ℕ) (κ : ℝ≥0) {k : I → ℕ}
    (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
    (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
    (D : ∀ i, Set (ComplexCharacterParameter F (P i)))
    (hv : ∀ i j, IsSquareIntegrableInducedForm K (hK i).isCompact rho hsmooth hcalc (p i) (iU i)
      (l i) (v i j))
    (hc : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (c i j) ∧ HasCompactSupport (c i j))
    (hD : ∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i)
    (hE : ∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i))
    (hreg : ∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
      E i j lam = (hK i).eisensteinSeries (v i j) lam) (g : AdelicGroupPoints F G) :
    ∑ i, ((nP i : ℂ))⁻¹ * ∫ x, ∑ j, c i j x *
        E i j (imaginaryParameter F (P i) (er i x : RealCharacterParameter F (P i)))
          (LeftCosetSpace.mk (canonicalRationalSubgroup F G) g).out
        ∂((κ : ℝ≥0∞) • spectralMeasure (m i)) =
      ∑ i, ((nP i : ℂ))⁻¹ * ∫ x, ∑ j, c i j x *
        E i j (imaginaryParameter F (P i) (er i x : RealCharacterParameter F (P i))) g
        ∂((κ : ℝ≥0∞) • spectralMeasure (m i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (relativeWavePacketDescent F G (P i) (M i) (U i) (A i) (p i) (iU i) (l i) (a i) (r i)
    (hA i) (hT i) hG (hU i) K (hK i) rho hsmooth hcalc _
    ⟨m i, er i, k i, v i, c i, E i, D i, fun j => hv i j, fun j => hc i j, hD i, hE i, hreg i,
      rfl⟩).2 g
  simp only [integral_smul_measure]
  rw [h]

end Family

end Langlands.Global
