import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableContinuation
import Langlands.Global.AdelicLeviTwistedPairingConvergence
import Langlands.Global.AdelicTwistedPairingQTerm
import Langlands.Global.AdelicEisensteinLineContinuation

/-! # Values of the regularized Levi pairing at prescribed twists -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical CompactlySupported NNReal ENNReal

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces SplitCentreCoordinates
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {K : Subgroup (AdelicGroupPoints F G)}
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δf" => simpleFinset ν hG hi
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom

/-- The weighted Levi integrals of a pair of forms converge on a negative coroot cone, given
rapid decay for the relative truncations on all standard `R ⊆ Q`. -/
theorem exists_negativeCorootParameters_leviConvergence
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) {SQ : Finset Roots} (hSQ : SQ ⊆ Δf) (Tp : V T) {c₀ : ℝ}
    (hD : ∀ SR : Finset Roots, SR ⊆ SQ → RelativeDecayAt hG hi hν D hK₀ hρ SR rho hsmooth Kinf c₀)
    (hTp : ∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) {φ ψ : Points → ℂ}
    (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots)))) [μM.IsHaarMeasure]
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots))) :
    ∃ C : ℝ, ∀ ω ∈ negativeCorootParameters ν D C,
      IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ SQ μM Tp e β x x' φ ψ ω := by
  choose C hC0 hC using fun SR : ↥SQ.powerset =>
    exists_integrable_leviPairing_of_eq hG hi hν D hK₀ hρ rho hsmooth hrho Kinf hSQ
      (Finset.mem_powerset.mp SR.2) Tp
      (fun φ' hφ' => hD SR.1 (Finset.mem_powerset.mp SR.2) φ' hφ' Tp hTp)
      hφ hψ (SQ : Set Roots) (finsetIndex_val_eq hG hi hν hSQ).symm μM e hβc hβs
      (-(x + parameterConj F _ x'))
  refine ⟨∑ SR, C SR, fun ω hω SR hSR => ?_⟩
  have hle : C ⟨SR, hSR⟩ ≤ ∑ R, C R :=
    Finset.single_le_sum (f := C) (fun R _ => hC0 R) (Finset.mem_univ _)
  have hint := hC ⟨SR, hSR⟩ ω fun α => (hω α).trans_le (neg_le_neg hle)
  refine hint.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [leviTwistedPairingIntegrand, leviPairingKernel]
  ring

set_option maxHeartbeats 1000000 in
/-- A value of `I_Q` at a prescribed twist gives a value of the regularized Levi integral at
that twist for any Haar measure and any continuous compactly supported weight, beyond the
relative truncation decay threshold. -/
theorem exists_hasRegularizedLeviTruncatedInnerProduct_of_regularValue
    (hRRD : RelativeTruncationRapidDecayStatement)
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hK : ∀ S : StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho)
    {m : ℕ} {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hcspan : Submodule.span ℝ (Set.range c) = relativeCentralDirections i)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure] (s : (Fin m → ℝ) → Points)
    (hs : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • c r))
    (hCc : ∀ f : C_c(Points, ℂ), ∫ g, f g ∂(Measure.haar : Measure Points) =
      ∫ y, ∫ x, f ((x : Points) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ))) :
    ∃ c₀ : ℝ, ∀ (S : StandardIndex hG hi ν) {φ ψ : Points → ℂ},
      (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[S.1] φ →
      (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[S.1] ψ →
    ∀ (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))), μM.IsHaarMeasure →
    ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
      (β : (Fin n → ℝ) → ℝ), Continuous β → HasCompactSupport β →
    ∀ (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν S.roots), ∀ g : Points,
        φ (map F _ G (Standard.parabolicHom i ν S.roots)
            (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * g) =
          parameterPower F _ x (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * φ g) →
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν S.roots), ∀ g : Points,
        ψ (map F _ G (Standard.parabolicHom i ν S.roots)
            (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * g) =
          parameterPower F _ x' (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * ψ g) →
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
    ∀ {ω₀ : V T →ₗ[ℝ] ℂ} {u : ℂ},
      HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ S.1 Tp φ ψ ω₀ u →
      ∃ v, HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ ω₀ v := by
  obtain ⟨c₀, hc₀⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay hRRD hG hi hν D hρ
    hKmax hK₀ hK hpos rho hsmooth hrho
  refine ⟨c₀, ?_⟩
  intro S φ ψ hφ hψ μM hμM n e β hβc hβs x x' hφx hψx Tp hTp ω₀ u hu
  have := hμM
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hSQ : S.1 ⊆ Δf := Finset.mem_powerset.mp S.2
  let I : Langlands.Global.StandardIndex F G i ν :=
    ⟨S.roots, fun α hα => (mem_simpleFinset hG hi).mp (hSQ hα)⟩
  have hφc : Continuous φ := hφ.2.1.1
  have hψc : Continuous ψ := hψ.2.1.1
  -- a Haar measure on `M_Q(𝔸)` compatible with the Iwasawa decomposition, and the comparison
  have : IsClosedImmersion ((𝓕).p I).hom.hom.left := (𝓕).isClosedImmersion_p I
  have : IsClosedImmersion ((𝓕).iU I ≫ (𝓕).p I).hom.hom.left := (𝓕).closedU I
  have : IsAffine ((𝓕).P I).X.left := (𝓕).affineP I
  have : IsAffine ((𝓕).M I).X.left := (𝓕).affineM I
  have : LocallyOfFiniteType ((𝓕).M I).X.hom := (𝓕).finiteTypeM I
  have : IsAffine ((𝓕).U I).X.left := (𝓕).affineU I
  obtain ⟨μM', hμM'h, hμM'⟩ : ∃ μM' : Measure (AdelicGroupPoints F
      (Standard.leviScheme i ν S.roots)), μM'.IsHaarMeasure ∧
      IsIwasawaCompatibleMeasure K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
        (Standard.unipotentToParabolic i ν S.roots) (Standard.leviToParabolic i ν S.roots) μM' :=
    iwasawaCompatibleMeasureExistence F G ((𝓕).P I) ((𝓕).M I) ((𝓕).U I) ((𝓕).A I) ((𝓕).p I)
      ((𝓕).iU I) ((𝓕).l I) ((𝓕).a I) ((𝓕).rootPresentation I) hG ((𝓕).isUnipotentRadical I)
      K (hK S) hKmax
  have := hμM'h
  set r : ℝ≥0 := Measure.haarScalarFactor μM μM' with hr
  have hμeq : μM = (r : ℝ≥0∞) • μM' := by
    rw [hr, ← ENNReal.smul_def]
    exact Measure.isMulLeftInvariant_eq_smul μM μM'
  -- the weight `β` as a combination of two weights of integral `1`
  let bump : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let β₀ : (Fin n → ℝ) → ℝ := bump.normed volume
  have hβ₀c : Continuous β₀ := bump.continuous_normed
  have hβ₀s : HasCompactSupport β₀ := bump.hasCompactSupport_normed
  have hβ₀1 : ∫ y, β₀ y = 1 := bump.integral_normed
  let a : ℝ := (∫ y, β y) - 1
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : (Fin n → ℝ) → ℝ, β₁ = fun y => β y - a * β₀ y := ⟨_, rfl⟩
  have hβ₁c : Continuous β₁ := hβ₁ ▸ hβc.sub (continuous_const.mul hβ₀c)
  have hβ₁s : HasCompactSupport β₁ := hβ₁ ▸ hβs.sub (hβ₀s.mul_left (f := fun _ => a))
  have hβ₁1 : ∫ y, β₁ y = 1 := by
    rw [hβ₁, integral_sub (hβc.integrable_of_hasCompactSupport hβs)
      ((hβ₀c.integrable_of_hasCompactSupport hβ₀s).const_mul a), integral_const_mul, hβ₀1]
    ring
  have hβeq : β = fun y => β₁ y + a * β₀ y := by
    funext y
    rw [hβ₁]
    ring
  have hD (SR : Finset Roots) (hRQ : SR ⊆ S.1) :
      RelativeDecayAt hG hi hν D hK₀ hρ SR rho hsmooth Kinf c₀ := hc₀ SR (hRQ.trans hSQ)
  obtain ⟨C₁, hC₁⟩ := exists_negativeCorootParameters_leviConvergence hG hi hν D hK₀ hρ rho hsmooth
    hrho hSQ Tp hD hTp hφ hψ μM' e hβ₁c hβ₁s x x'
  obtain ⟨C₂, hC₂⟩ := exists_negativeCorootParameters_leviConvergence hG hi hν D hK₀ hρ rho hsmooth
    hrho hSQ Tp hD hTp hφ hψ μM' e hβ₀c hβ₀s x x'
  obtain ⟨C₃, hC₃⟩ := exists_negativeCorootParameters_leviConvergence hG hi hν D hK₀ hρ rho hsmooth
    hrho hSQ Tp hD hTp hφ hψ μM e hβc hβs x x'
  let C := max (max C₁ C₂) C₃
  let W := negativeCorootParameters ν D C
  have hWo (N : ℕ) (e' : (Fin N → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)) : IsOpen (e' ⁻¹' W) :=
    isOpen_preimage_negativeCorootParameters hG hi D C e'
  have hWne : W.Nonempty := negativeCorootParameters_nonempty hG hi hν D C
  have hmem {ω : V T →ₗ[ℝ] ℂ} (hω : ω ∈ W) {a : ℝ} (ha : a ≤ C) :
      ω ∈ negativeCorootParameters ν D a := fun α => (hω α).trans_le (neg_le_neg ha)
  have hW₁ (ω : V T →ₗ[ℝ] ℂ) (hω : ω ∈ W) :=
    hC₁ ω (hmem hω ((le_max_left _ _).trans (le_max_left _ _)))
  have hW₀ (ω : V T →ₗ[ℝ] ℂ) (hω : ω ∈ W) :=
    hC₂ ω (hmem hω ((le_max_right _ _).trans (le_max_left _ _)))
  have hW (ω : V T →ₗ[ℝ] ℂ) (hω : ω ∈ W) := hC₃ ω (hmem hω (le_max_right _ _))
  -- values of the continuations of the Levi integrals for `μM'` and the weights `β₁`, `β₀`
  have hv₁ := hasRegularizedLeviTruncatedInnerProduct_of_hasRegularizedTruncatedInnerProduct hG hi
    hν D hK₀ hρ hSQ Tp hφc hψc hφ.1 hψ.1 x
    x' hφx hψx hc hcspan μ₁ s hs hCc μM' hμM'h hμM' e
    hβ₁c.measurable hβ₁1 hWo hWne hW₁ hu
  have hv₀ := hasRegularizedLeviTruncatedInnerProduct_of_hasRegularizedTruncatedInnerProduct hG hi
    hν D hK₀ hρ hSQ Tp hφc hψc hφ.1 hψ.1 x x' hφx hψx hc hcspan μ₁ s hs hCc μM' hμM'h hμM' e
    hβ₀c.measurable hβ₀1 hWo hWne hW₀ hu
  -- the combination
  have hsum := hasContinuationValue_sum (Finset.univ : Finset (Fin 2))
    (J := ![fun ω => leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM' Tp e β₁
        x x' φ ψ ω,
      fun ω => leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM' Tp e β₀
        x x' φ ψ ω])
    (C := ![{ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM' Tp e β₁
        x x' φ ψ ω},
      {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM' Tp e β₀
        x x' φ ψ ω}])
    (fun j _ => by
      fin_cases j
      · exact isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct hG hi hν D hK₀ hρ μM' Tp e
          β₁ _ _ hSQ φ ψ
      · exact isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct hG hi hν D hK₀ hρ μM' Tp e
          β₀ _ _ hSQ φ ψ)
    ![(r : ℂ), (r : ℂ) * a] (ω₀ := ω₀) (v := ![_, _])
    (fun j _ => by
      fin_cases j
      · exact hv₁
      · exact hv₀)
    (J' := fun ω => leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β
      x x' φ ψ ω)
    (C' := {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM Tp e β
      x x' φ ψ ω})
    (W := W) hWo hWne
    (fun ω hω j _ => by
      fin_cases j
      · exact hW₁ ω hω
      · exact hW₀ ω hω)
    hW
    (fun ω hω => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hμeq, hβeq, leviTwistedTruncatedInnerProduct_smul_weight_add hG hi D hK₀ hρ S.1 μM' r
        Tp e β₁ β₀ a x x' φ ψ ω (hW₁ ω hω) (hW₀ ω hω)]
      ring)
  exact ⟨_, (hasRegularizedLeviTruncatedInnerProduct_iff hG hi D hK₀ hρ μM Tp e β _ _ φ ψ ω₀
    _).mpr hsum⟩

include hν in
/-- A regularized Levi value at a twist that factors through `𝔞_Q` is a value at zero. -/
theorem hasRegularizedLeviTruncatedInnerProduct_zero_of_centralTwist {SQ : Finset Roots}
    (hSQ : SQ ⊆ Δf)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots)))) (Tp : V T)
    {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (β : (Fin n → ℝ) → ℝ)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (φ ψ : Points → ℂ) {ξ : V T →ₗ[ℝ] ℂ}
    (hξ : ∀ v, ξ (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) = ξ v) {w : ℂ}
    (hw : HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ SQ μM Tp e β x x' φ ψ ξ w) :
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ SQ μM Tp e β x x' φ ψ 0 w := by
  obtain ⟨I, U, W, hI, hU, hval, hWo, ⟨ω₁, hω₁⟩, hW⟩ := hw
  let W' := (· + ξ) ⁻¹' W
  refine ⟨fun ω => I (ω + ξ), (· + ξ) ⁻¹' U, W',
    EisensteinLine.isMeromorphicInCoordinatesOn_comp_add_const hI ξ,
    by simpa only [Set.mem_preimage, zero_add] using hU,
    by simpa only [zero_add] using hval, ?_, ⟨ω₁ - ξ, ?_⟩, ?_⟩
  · intro N c
    have hpre : c ⁻¹' W' = (· + c.symm ξ) ⁻¹' (c ⁻¹' W) := by
      ext z
      simp only [W', Set.mem_preimage, map_add, LinearEquiv.apply_symm_apply]
    rw [hpre]
    exact (hWo N c).preimage (continuous_id.add_const _)
  · simpa only [W', Set.mem_preimage, sub_add_cancel] using hω₁
  · intro ω hω
    obtain ⟨hconv, heq⟩ := hW (ω + ξ) hω
    have hminus : ∀ v, (-ξ) (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) =
        (-ξ) v := by
      intro v
      simp only [LinearMap.neg_apply, hξ]
    refine ⟨?_, heq.trans (leviTwistedTruncatedInnerProduct_add hG hi hν D hK₀ hρ
      hSQ μM Tp e β x x' φ ψ ω hξ)⟩
    simpa only [add_neg_cancel_right] using
      isLeviTwistedTruncatedInnerProductConvergent_add hG hi hν D hK₀ hρ hSQ μM Tp e β
        x x' φ ψ hminus hconv

end Langlands.Global.ArthurTruncation
