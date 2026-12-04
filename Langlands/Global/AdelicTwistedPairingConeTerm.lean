import Langlands.Global.AdelicTwistedPairingIsotypic
import Langlands.Analysis.Meromorphic.RootFactorizedExpansion

/-! # The `Q`-term of Lapid's twisted integral as a cone integral

For standard parabolic subgroups `Q ⊆ P` and forms `ϕ`, `ψ` on `Q(F) U_Q(𝔸) \ G(𝔸)` with pure
exponents `κ`, `κ'` along `A_Q`, the `Q`-term of `I_P(ϕ, ψ, τ̂_P, T, ω)` is the integral over a
translated cone of an exponential times a polynomial, and is given in closed form by
`exists_twistedPairing_coneTerm`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus
  Langlands.Analysis.ConeIntegral

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "Δf" => simpleFinset ν hG hi

variable (SQ : Finset (characterLattice T))

set_option quotPrecheck false in
local notation "ΓQ" => parabolicRationalNormOneSubgroup ((𝓕).p Q[SQ])

/-- The exponent of the cone integral of the `Q`-term: the real-linear form
`x ↦ ω(v(x)) + ⟨Λ, log b(x)⟩` on the cone coordinates `ℝ^{Δ_0 ∖ Δ_0^Q}`, for `ω ∈ 𝔞_{0,ℂ}^*` and a
complex parameter `Λ` of `Q`. -/
def twistedPairingConeExponent (ω : V T →ₗ[ℝ] ℂ) (Λ : ComplexCharacterParameter F ((𝓕).P Q[SQ])) :
    ((Δf \ SQ : Finset Roots) → ℝ) →ₗ[ℝ] ℂ :=
  ω.comp (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi)) +
    ((complexParameterPairing F ((𝓕).P Q[SQ]) Λ).comp (splitLog hG hi hν SQ)).comp
      (coneIndexLinearEquiv hG hi hν SQ).toLinearMap

theorem twistedPairingConeExponent_apply (ω : V T →ₗ[ℝ] ℂ) (Λ : ComplexCharacterParameter F ((𝓕).P Q[SQ]))
    (x : (Δf \ SQ : Finset Roots) → ℝ) :
    twistedPairingConeExponent hG hi hν D SQ ω Λ x =
      ω (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi) x) +
        complexParameterPairing F ((𝓕).P Q[SQ]) Λ
          (splitLog hG hi hν SQ (coneIndexLinearEquiv hG hi hν SQ x)) :=
  rfl

variable (hSQ : SQ ⊆ simpleFinset ν hG hi)

/-- The vectors `u_j = coneEquiv e_j` for the cone of the `Q`-term for `P` (`Δ_0^P = SP`), in
cone coordinates. Since `coneEquiv` maps the open negative orthant onto the cone, `u_j` is the
negative of the `j`-th generating ray `−u_j` of the cone. -/
def coneEdge (SP : Finset Roots) (j : (Δf \ SQ : Finset Roots)) :
    (Δf \ SQ : Finset Roots) → ℝ :=
  coneEquiv (ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi))
    (ArthurRelative.coneRootSet SQ Δf SP) (bvec j)

include hSQ in
/-- The cut-off of the `Q`-term is nonzero on a nonempty open set of coroot coordinates. -/
theorem exists_isOpen_splitCutoff_ne_zero {SP : Finset Roots} (hQP : SQ ⊆ SP) (hSP : SP ⊆ Δf)
    (Tp : V T) :
    ∃ U : Set ((𝓕).relativeSimpleRoots Q[SQ] → ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, splitCutoff hG hi hν D SQ SP Tp x ≠ 0 := by
  have hb := ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi)
  refine ⟨{x | (coneIndexLinearEquiv hG hi hν SQ).symm x -
      ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp ∈
      region (ArthurRelative.coneRootForm hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi))
        (ArthurRelative.coneWeightForm SQ Δf) (ArthurRelative.coneRootSet SQ Δf SP) 0},
    ?_, ?_, fun x hx => ?_⟩
  · have hc : Continuous fun x : (𝓕).relativeSimpleRoots Q[SQ] → ℝ =>
        (coneIndexLinearEquiv hG hi hν SQ).symm x -
          ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp :=
      ((coneIndexLinearEquiv hG hi hν SQ).symm.toLinearMap.continuous_of_finiteDimensional).sub
        continuous_const
    exact (isOpen_region
      (ArthurRelative.coneRootForm hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi))
      (ArthurRelative.coneWeightForm SQ Δf) (ArthurRelative.coneRootSet SQ Δf SP) 0).preimage hc
  · obtain ⟨y, hy⟩ := region_nonempty hb (ArthurRelative.coneRootSet SQ Δf SP) 0
    refine ⟨coneIndexLinearEquiv hG hi hν SQ
      (y + ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp), ?_⟩
    change (coneIndexLinearEquiv hG hi hν SQ).symm (coneIndexLinearEquiv hG hi hν SQ
      (y + ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp)) -
        ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp ∈
      region (ArthurRelative.coneRootForm hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi))
        (ArthurRelative.coneWeightForm SQ Δf) (ArthurRelative.coneRootSet SQ Δf SP) 0
    rw [LinearEquiv.symm_apply_apply, add_sub_cancel_right]
    exact hy
  · have h := splitCutoff_coneIndex hG hi hν D SQ hSQ hQP hSP Tp
      ((coneIndexLinearEquiv hG hi hν SQ).symm x)
    rw [LinearEquiv.apply_symm_apply] at h
    have hx' : (coneIndexLinearEquiv hG hi hν SQ).symm x ∈
        {h | h - ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp ∈
          region (ArthurRelative.coneRootForm hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi))
            (ArthurRelative.coneWeightForm SQ Δf) (ArthurRelative.coneRootSet SQ Δf SP) 0} := hx
    rw [h, Set.indicator_of_mem hx']
    exact one_ne_zero

/-- **The `Q`-term as a cone integral in closed form.** There is a constant `c > 0`, depending
only on `Q`, with the following property. Let `Q ⊆ P`, let `(node_r, Q_r, R_r)` be closed-form
data of degree `2n` for the cone of the `Q`-term (`IsTranslatedConeData`), let `ϕ`, `ψ` be
continuous functions on `U_Q(𝔸) M_Q(F) \ G(𝔸)` whose relative truncations have pure exponents `κ`,
`κ'` and degree at most `n` along `A_Q`, and let `ω` be such that the exponent
`λ = twistedPairingConeExponent ω (κ + conj κ' − 2ρ_Q)` has positive real part on the vectors
`u_j = coneEdge j`, that is, `Re λ` is negative on every generating ray `−u_j` of the cone, and the
integrand of the `Q`-term is integrable on `Q(F) \ G(𝔸)¹`. Then the functions
`(m, k) ↦ Λ^{T,Q}ϕ(b(x) m k) conj(Λ^{T,Q}ψ(b(x) m k))` are integrable on `M_Q(𝔸)¹ × K` for every `x`,
and the `Q`-term is
`c C e^{λ(t(T))} ∑_r e^{−⟨κ + conj κ', log b(node_r)⟩} J_r Q_r(t(T)) RegInt(λ(u_·), R_r)`,
where `J_r` is the integral of that function at `x = node_r` and `t(T) = (ϖ_α(T))_α`. -/
theorem exists_twistedPairing_coneTerm :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ SP : Finset Roots, SQ ⊆ SP → SP ⊆ Δf → ∀ (n : ℕ) (ρ : Type)
      [Fintype ρ] (node : ρ → (Δf \ SQ : Finset Roots) → ℝ)
      (Qc : ρ → ((Δf \ SQ : Finset Roots) → ℝ) → ℂ)
      (Rc : ρ → MvPolynomial (Δf \ SQ : Finset Roots) ℂ),
      IsTranslatedConeData
        (ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi))
        (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ)) (ArthurRelative.coneRootSet SQ Δf SP)
        (n + n) node Qc Rc →
      ∀ (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ]))
        (ϕ ψ : Points → ℂ), Continuous ϕ → Continuous ψ →
        IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
          ((𝓕).l Q[SQ])) ϕ →
        IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
          ((𝓕).l Q[SQ])) ψ →
        (∀ y : Points, ∃ p ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P Q[SQ])) n,
          ∀ a : (𝓕).positiveSplitComponent Q[SQ],
            relativeTruncation hG hi D hK hρ SQ Tp ϕ
                (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val * y) =
              parameterPower F ((𝓕).P Q[SQ]) κ a.val *
                p (characterLog F ((𝓕).P Q[SQ]) a.val)) →
        (∀ y : Points, ∃ q ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P Q[SQ])) n,
          ∀ a : (𝓕).positiveSplitComponent Q[SQ],
            relativeTruncation hG hi D hK hρ SQ Tp ψ
                (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val * y) =
              parameterPower F ((𝓕).P Q[SQ]) κ' a.val *
                q (characterLog F ((𝓕).P Q[SQ]) a.val)) →
        (∀ j, 0 < (twistedPairingConeExponent hG hi hν D SQ ω
          (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
            (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
          (coneEdge hG hi hν D SQ hSQ SP j)).re) →
        Integrable (fun q : LeftCosetSpace ΓQ =>
            twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ
              ((q.out : normOneSubgroup F G) : Points))
          (LeftCosetSpace.haarQuotientMeasure ΓQ (isDiscrete_parabolicRationalNormOneSubgroup _)) →
        (∀ x, Integrable (splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ x)
          ((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) ∧
        ∫ q : LeftCosetSpace ΓQ, twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ
            ((q.out : normOneSubgroup F G) : Points)
            ∂(LeftCosetSpace.haarQuotientMeasure ΓQ
              (isDiscrete_parabolicRationalNormOneSubgroup _)) =
          (c : ℝ) * ((changeConst (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ))
              (coneEquiv (ArthurRelative.mixed_bijective hG hi D hν hSQ
                (coe_simpleFinset_subset hG hi)) (ArthurRelative.coneRootSet SQ Δf SP)) : ℂ) *
            Complex.exp (twistedPairingConeExponent hG hi hν D SQ ω
              (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
                (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
              (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp)) *
            ∑ r, (Complex.exp (-(twistedPairingConeExponent hG hi hν D SQ 0
                  (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (node r))) *
                ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ
                  (coneIndexLinearEquiv hG hi hν SQ (node r)) y
                  ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) *
              (Qc r (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp) *
                negativeOrthantRegularizedIntegral (fun j => twistedPairingConeExponent hG hi hν D SQ ω
                  (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
                    (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
                  (coneEdge hG hi hν D SQ hSQ SP j)) (Rc r))) := by
  obtain ⟨c, hc, hC⟩ := exists_twistedPairingIntegrand_splitIntegral hG hi hν D hK hρ hSQ
  refine ⟨c, hc, fun SP hQP hSP n ρ _ node Qc Rc hdata Tp ω κ κ' ϕ ψ hϕc hψc hϕinv hψinv hϕ hψ
    hz hint => ?_⟩
  obtain ⟨hall, ⟨Pbar, hPbar, hPe⟩, heq⟩ := hC SP hQP hSP Tp ω κ κ' n ϕ ψ hϕc hψc hϕinv hψinv
    hϕ hψ (exists_isOpen_splitCutoff_ne_zero hG hi hν D SQ hSQ hQP hSP Tp) hint
  clear hC hint hϕ hψ
  refine ⟨hall, ?_⟩
  rw [heq]
  clear heq
  congr 1
  set lam := twistedPairingConeExponent hG hi hν D SQ ω (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
    (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ])) with hlam
  obtain ⟨p, hpdef⟩ : ∃ p : ((Δf \ SQ : Finset Roots) → ℝ) → ℂ,
      p = fun h => Pbar (coneIndexLinearEquiv hG hi hν SQ h) := ⟨_, rfl⟩
  have hpx : ∀ h, p h = Pbar (coneIndexLinearEquiv hG hi hν SQ h) := fun h => by rw [hpdef]
  have hpmem : p ∈ polynomialFunctions ((Δf \ SQ : Finset Roots) → ℝ) (n + n) := by
    rw [hpdef]
    exact polynomialFunctions_comp_linear (coneIndexLinearEquiv hG hi hν SQ).toLinearMap hPbar
  have hpt : ∀ x' : (Δf \ SQ : Finset Roots) → ℝ,
      ((((𝓕).relativeSplitCoordinateDensity Q[SQ]
          (coneIndexLinearEquiv hG hi hν SQ x')).toReal : ℝ) : ℂ) *
        (Complex.exp (ω ((𝓕).relativeSplitVector Q[SQ] (coneIndexLinearEquiv hG hi hν SQ x'))) *
          splitCutoff hG hi hν D SQ SP Tp (coneIndexLinearEquiv hG hi hν SQ x') *
          ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ (coneIndexLinearEquiv hG hi hν SQ x') y
            ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) =
      {h | h - ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp ∈ region
        (ArthurRelative.coneRootForm hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi))
        (ArthurRelative.coneWeightForm SQ Δf) (ArthurRelative.coneRootSet SQ Δf SP) 0}.indicator
        (fun h => Complex.exp (lam h) * p h) x' := by
    intro x'
    have hω : ω ((𝓕).relativeSplitVector Q[SQ] (coneIndexLinearEquiv hG hi hν SQ x')) =
        ω (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi)
          x') := congrArg ω (relativeSplitVector_coneIndex hG hi hν D SQ hSQ x')
    rw [hPe, relativeSplitCoordinateDensity_toReal_eq_cexp hG hi hν hK hρ SQ, hω,
      splitCutoff_coneIndex hG hi hν D SQ hSQ hQP hSP Tp x']
    by_cases hm : x' ∈ {h | h - ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp ∈ region
        (ArthurRelative.coneRootForm hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi))
        (ArthurRelative.coneWeightForm SQ Δf) (ArthurRelative.coneRootSet SQ Δf SP) 0}
    · simp only [Set.indicator_of_mem hm]
      rw [hpx x', hlam, twistedPairingConeExponent_apply, sub_eq_add_neg]
      simp only [map_add, LinearMap.add_apply, Complex.exp_add]
      ring
    · simp only [Set.indicator_of_notMem hm, mul_zero, zero_mul]
  have hcv := ((volume_measurePreserving_piCongrLeft (fun _ => ℝ)
    (coneIndexEquiv hG hi hν SQ)).integral_comp'
    (fun x : (𝓕).relativeSimpleRoots Q[SQ] → ℝ =>
      ((((𝓕).relativeSplitCoordinateDensity Q[SQ] x).toReal : ℝ) : ℂ) *
        (Complex.exp (ω ((𝓕).relativeSplitVector Q[SQ] x)) * splitCutoff hG hi hν D SQ SP Tp x *
          ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ x y
            ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))))).symm
  have hI := (hdata.2 p hpmem lam (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp) hz).2
  have hnode : ∀ r, p (node r) = Complex.exp (-(twistedPairingConeExponent hG hi hν D SQ 0
      (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (node r))) *
      ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ (coneIndexLinearEquiv hG hi hν SQ (node r)) y
        ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK)) := by
    intro r
    rw [hpx, hPe, twistedPairingConeExponent_apply, LinearMap.zero_apply, zero_add, ← mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  refine hcv.trans ((integral_congr_ae (Filter.Eventually.of_forall hpt)).trans (hI.trans ?_))
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  rw [hnode r]
  rfl

/-- The constant `c > 0` of `exists_twistedPairing_coneTerm`, a choice depending only on `Q`. -/
def coneTermConstant : ℝ≥0 :=
  (exists_twistedPairing_coneTerm hG hi hν D hK hρ SQ hSQ).choose

theorem coneTermConstant_pos : 0 < coneTermConstant hG hi hν D hK hρ SQ hSQ :=
  (exists_twistedPairing_coneTerm hG hi hν D hK hρ SQ hSQ).choose_spec.1

/-- The closed form of `exists_twistedPairing_coneTerm` for the constant `coneTermConstant`. -/
theorem twistedPairing_coneTerm_spec :
    ∀ SP : Finset Roots, SQ ⊆ SP → SP ⊆ Δf → ∀ (n : ℕ) (ρ : Type)
      [Fintype ρ] (node : ρ → (Δf \ SQ : Finset Roots) → ℝ)
      (Qc : ρ → ((Δf \ SQ : Finset Roots) → ℝ) → ℂ)
      (Rc : ρ → MvPolynomial (Δf \ SQ : Finset Roots) ℂ),
      IsTranslatedConeData
        (ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi))
        (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ)) (ArthurRelative.coneRootSet SQ Δf SP)
        (n + n) node Qc Rc →
      ∀ (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ]))
        (ϕ ψ : Points → ℂ), Continuous ϕ → Continuous ψ →
        IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
          ((𝓕).l Q[SQ])) ϕ →
        IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
          ((𝓕).l Q[SQ])) ψ →
        (∀ y : Points, ∃ p ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P Q[SQ])) n,
          ∀ a : (𝓕).positiveSplitComponent Q[SQ],
            relativeTruncation hG hi D hK hρ SQ Tp ϕ
                (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val * y) =
              parameterPower F ((𝓕).P Q[SQ]) κ a.val *
                p (characterLog F ((𝓕).P Q[SQ]) a.val)) →
        (∀ y : Points, ∃ q ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P Q[SQ])) n,
          ∀ a : (𝓕).positiveSplitComponent Q[SQ],
            relativeTruncation hG hi D hK hρ SQ Tp ψ
                (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val * y) =
              parameterPower F ((𝓕).P Q[SQ]) κ' a.val *
                q (characterLog F ((𝓕).P Q[SQ]) a.val)) →
        (∀ j, 0 < (twistedPairingConeExponent hG hi hν D SQ ω
          (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
            (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
          (coneEdge hG hi hν D SQ hSQ SP j)).re) →
        Integrable (fun q : LeftCosetSpace ΓQ =>
            twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ
              ((q.out : normOneSubgroup F G) : Points))
          (LeftCosetSpace.haarQuotientMeasure ΓQ (isDiscrete_parabolicRationalNormOneSubgroup _)) →
        (∀ x, Integrable (splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ x)
          ((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) ∧
        ∫ q : LeftCosetSpace ΓQ, twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ
            ((q.out : normOneSubgroup F G) : Points)
            ∂(LeftCosetSpace.haarQuotientMeasure ΓQ
              (isDiscrete_parabolicRationalNormOneSubgroup _)) =
          (coneTermConstant hG hi hν D hK hρ SQ hSQ : ℝ) * ((changeConst (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ))
              (coneEquiv (ArthurRelative.mixed_bijective hG hi D hν hSQ
                (coe_simpleFinset_subset hG hi)) (ArthurRelative.coneRootSet SQ Δf SP)) : ℂ) *
            Complex.exp (twistedPairingConeExponent hG hi hν D SQ ω
              (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
                (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
              (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp)) *
            ∑ r, (Complex.exp (-(twistedPairingConeExponent hG hi hν D SQ 0
                  (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (node r))) *
                ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ
                  (coneIndexLinearEquiv hG hi hν SQ (node r)) y
                  ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) *
              (Qc r (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp) *
                negativeOrthantRegularizedIntegral (fun j => twistedPairingConeExponent hG hi hν D SQ ω
                  (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
                    (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
                  (coneEdge hG hi hν D SQ hSQ SP j)) (Rc r))) :=
  (exists_twistedPairing_coneTerm hG hi hν D hK hρ SQ hSQ).choose_spec.2

open Langlands.Analysis.Meromorphic in
/-- `twistedPairingConeExponent ω Λ x = ω(v(x)) + twistedPairingConeExponent 0 Λ x`: the exponent is affine in `ω`. -/
theorem twistedPairingConeExponent_eq_evalAt_add (ω : V T →ₗ[ℝ] ℂ)
    (Λ : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (x : (Δf \ SQ : Finset Roots) → ℝ) :
    twistedPairingConeExponent hG hi hν D SQ ω Λ x =
      evalAt (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf
        (coe_simpleFinset_subset hG hi) x) ω + twistedPairingConeExponent hG hi hν D SQ 0 Λ x := by
  rw [twistedPairingConeExponent_apply, twistedPairingConeExponent_apply, LinearMap.zero_apply, zero_add]
  rfl

/-- The parameters `ω` at which no exponent `twistedPairingConeExponent ω Λ` vanishes on a vector
`u_j = coneEdge j`, the negative of a generating ray of the cone of the `Q`-term: the complement of
finitely many affine hyperplanes. -/
def coneRegularSet (SP : Finset Roots) (Λ : ComplexCharacterParameter F ((𝓕).P Q[SQ])) :
    Set (V T →ₗ[ℝ] ℂ) :=
  {ω | ∀ j, twistedPairingConeExponent hG hi hν D SQ ω Λ (coneEdge hG hi hν D SQ hSQ SP j) ≠ 0}

open Langlands.Analysis.Meromorphic in
theorem coneRegularSet_eq (SP : Finset Roots) (Λ : ComplexCharacterParameter F ((𝓕).P Q[SQ])) :
    coneRegularSet hG hi hν D SQ hSQ SP Λ =
      affineNonvanishing
        (fun j => evalAt (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf
          (coe_simpleFinset_subset hG hi) (coneEdge hG hi hν D SQ hSQ SP j)))
        (fun j => twistedPairingConeExponent hG hi hν D SQ 0 Λ (coneEdge hG hi hν D SQ hSQ SP j)) := by
  ext ω
  constructor
  · intro h j
    have h1 := h j
    rw [twistedPairingConeExponent_eq_evalAt_add] at h1
    exact h1
  · intro h j
    rw [twistedPairingConeExponent_eq_evalAt_add]
    exact h j

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The vectors `u_j = coneEdge j`, the negatives of the generating rays of the cone of the
`Q`-term, have nonzero images in `𝔞_0`. -/
theorem splitCoordinateVector_coneEdge_ne_zero (SP : Finset Roots)
    (j : (Δf \ SQ : Finset Roots)) :
    ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi)
      (coneEdge hG hi hν D SQ hSQ SP j) ≠ 0 := by
  intro h
  have h0 : coneEdge hG hi hν D SQ hSQ SP j = 0 :=
    ArthurRelative.splitCoordinateVector_injective hG hi D hν hSQ (coe_simpleFinset_subset hG hi)
      (h.trans (map_zero _).symm)
  have h1 : bvec j = 0 :=
    (coneEquiv (ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi))
      (ArthurRelative.coneRootSet SQ Δf SP)).injective (h0.trans (map_zero _).symm)
  have h2 := congrFun h1 j
  simp [bvec] at h2

open Langlands.Analysis.Meromorphic in
/-- `coneRegularSet` is open and dense in linear coordinates. -/
theorem isOpenDenseInCoordinates_coneRegularSet (SP : Finset Roots)
    (Λ : ComplexCharacterParameter F ((𝓕).P Q[SQ])) :
    IsOpenDenseInCoordinates (coneRegularSet hG hi hν D SQ hSQ SP Λ) := by
  rw [coneRegularSet_eq]
  exact isOpenDenseInCoordinates_affineNonvanishing _ _ fun j =>
    evalAt_ne_zero (splitCoordinateVector_coneEdge_ne_zero hG hi hν D SQ hSQ SP j)

open Langlands.Analysis.Meromorphic in
/-- **Meromorphy of the closed form in `ω`.** For fixed `x₀`, a constant `a` and a polynomial `R`,
`ω ↦ a e^{λ_ω(x₀)} RegInt(λ_ω(u_·), R)` with `λ_ω = twistedPairingConeExponent ω Λ` is meromorphic in linear
coordinates with domain of holomorphy `coneRegularSet`. -/
theorem isMeromorphicInCoordinatesOn_coneKernel (SP : Finset Roots)
    (Λ : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (x₀ : (Δf \ SQ : Finset Roots) → ℝ) (a : ℂ)
    (R : MvPolynomial (Δf \ SQ : Finset Roots) ℂ) :
    IsMeromorphicInCoordinatesOn
      (fun ω => a * Complex.exp (twistedPairingConeExponent hG hi hν D SQ ω Λ x₀) *
        negativeOrthantRegularizedIntegral
          (fun j => twistedPairingConeExponent hG hi hν D SQ ω Λ (coneEdge hG hi hν D SQ hSQ SP j)) R)
      (coneRegularSet hG hi hν D SQ hSQ SP Λ) := by
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  rw [coneRegularSet_eq]
  have h := isMeromorphicInCoordinatesOn_cexp_mul_negativeOrthantRegularizedIntegral
    (evalAt (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf
      (coe_simpleFinset_subset hG hi) x₀)) (twistedPairingConeExponent hG hi hν D SQ 0 Λ x₀) a
    (fun j => evalAt (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf
      (coe_simpleFinset_subset hG hi) (coneEdge hG hi hν D SQ hSQ SP j)))
    (fun j => twistedPairingConeExponent hG hi hν D SQ 0 Λ (coneEdge hG hi hν D SQ hSQ SP j))
    (fun j => evalAt_ne_zero (splitCoordinateVector_coneEdge_ne_zero hG hi hν D SQ hSQ SP j)) R
  have hfun : (fun ω => a * Complex.exp (twistedPairingConeExponent hG hi hν D SQ ω Λ x₀) *
      negativeOrthantRegularizedIntegral
        (fun j => twistedPairingConeExponent hG hi hν D SQ ω Λ (coneEdge hG hi hν D SQ hSQ SP j)) R) =
      fun ω => a * Complex.exp (evalAt (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf
          (coe_simpleFinset_subset hG hi) x₀) ω + twistedPairingConeExponent hG hi hν D SQ 0 Λ x₀) *
        negativeOrthantRegularizedIntegral
          (fun j => evalAt (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf
            (coe_simpleFinset_subset hG hi) (coneEdge hG hi hν D SQ hSQ SP j)) ω +
            twistedPairingConeExponent hG hi hν D SQ 0 Λ (coneEdge hG hi hν D SQ hSQ SP j)) R := by
    funext ω
    have hj : (fun j => twistedPairingConeExponent hG hi hν D SQ ω Λ (coneEdge hG hi hν D SQ hSQ SP j)) =
        fun j => evalAt (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf
            (coe_simpleFinset_subset hG hi) (coneEdge hG hi hν D SQ hSQ SP j)) ω +
          twistedPairingConeExponent hG hi hν D SQ 0 Λ (coneEdge hG hi hν D SQ hSQ SP j) :=
      funext fun j => twistedPairingConeExponent_eq_evalAt_add hG hi hν D SQ ω Λ _
    rw [twistedPairingConeExponent_eq_evalAt_add hG hi hν D SQ ω Λ x₀, hj]
  rw [hfun]
  exact h

/-- **The convergence region of the cone integral.** If `C` is at least the sum of the
`|Re twistedPairingConeExponent 0 Λ (e_α)|` and `Re ω(β^∨) < −C` for all simple roots `β`, then the exponent
`twistedPairingConeExponent ω Λ` has positive real part on every vector `u_j = coneEdge j`, so its
real part is negative on every generating ray `−u_j` of the cone of the `Q`-term. -/
theorem re_twistedPairingConeExponent_coneEdge_pos (SP : Finset Roots)
    (Λ : ComplexCharacterParameter F ((𝓕).P Q[SQ])) {C : ℝ}
    (hC : ∑ α, |(twistedPairingConeExponent hG hi hν D SQ 0 Λ (bvec α)).re| ≤ C) {ω : V T →ₗ[ℝ] ℂ}
    (hω : ω ∈ negativeCorootParameters ν D C) (j : (Δf \ SQ : Finset Roots)) :
    0 < (twistedPairingConeExponent hG hi hν D SQ ω Λ (coneEdge hG hi hν D SQ hSQ SP j)).re := by
  have hC0 : 0 ≤ C := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hC
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hω' : ∀ β : Δ,
      (ω (D.realCoroot ⟨β.1, simpleRelativeRoots_subset_relativeRoots i ν β.2⟩)).re < -C := hω
  refine ArthurRelative.re_apply_coneEquiv_pos hG hi D hν hSQ (coe_simpleFinset_subset hG hi)
    (ArthurRelative.coneRootSet SQ Δf SP) (twistedPairingConeExponent hG hi hν D SQ ω Λ) (fun α => ?_) j
  have hαΔ : α.1 ∈ Δ := coe_simpleFinset_subset hG hi (Finset.mem_sdiff.mp α.2).1
  have hαQ : α.1 ∉ (SQ : Set Roots) := (Finset.mem_sdiff.mp α.2).2
  have h1 : (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩))).re < -C := by
    refine lt_of_le_of_lt (ArthurRelative.re_apply_levelProjection_realCoroot_le hG hi D hν hSQΔ
      hαΔ hαQ ω fun β hβ => ?_) (hω' ⟨α.1, hαΔ⟩)
    exact (hω' ⟨β, hSQΔ hβ⟩).le.trans (by linarith)
  have h2 : |(twistedPairingConeExponent hG hi hν D SQ 0 Λ (bvec α)).re| ≤ C :=
    (Finset.single_le_sum (f := fun α => |(twistedPairingConeExponent hG hi hν D SQ 0 Λ (bvec α)).re|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ α)).trans hC
  have h3 : twistedPairingConeExponent hG hi hν D SQ ω Λ (bvec α) =
      ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
        (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩)) +
      twistedPairingConeExponent hG hi hν D SQ 0 Λ (bvec α) := by
    rw [twistedPairingConeExponent_apply, twistedPairingConeExponent_apply, LinearMap.zero_apply, zero_add,
      ArthurRelative.splitCoordinateVector_bvec]
  rw [h3, Complex.add_re]
  linarith [le_abs_self (twistedPairingConeExponent hG hi hν D SQ 0 Λ (bvec α)).re]

/-- **The closed form of the `Q`-term for a pair of forms with pure exponents** `κ`, `κ'`: the
right side of `exists_twistedPairing_coneTerm`, as a function of `ω` and `T`, for a constant
`cQ` and closed-form data `(node_r, Q_r, R_r)`. -/
def pairTermValue (SP : Finset Roots) {ρ : Type} [Fintype ρ]
    (node : ρ → (Δf \ SQ : Finset Roots) → ℝ) (Qc : ρ → ((Δf \ SQ : Finset Roots) → ℝ) → ℂ)
    (Rc : ρ → MvPolynomial (Δf \ SQ : Finset Roots) ℂ) (cQ : ℝ≥0)
    (κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (ϕ ψ : Points → ℂ)
    (ω : V T →ₗ[ℝ] ℂ) (Tp : V T) : ℂ :=
  (cQ : ℝ) * ((changeConst (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ))
      (coneEquiv (ArthurRelative.mixed_bijective hG hi D hν hSQ
        (coe_simpleFinset_subset hG hi)) (ArthurRelative.coneRootSet SQ Δf SP)) : ℂ) *
    Complex.exp (twistedPairingConeExponent hG hi hν D SQ ω
      (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
      (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp)) *
    ∑ r, (Complex.exp (-(twistedPairingConeExponent hG hi hν D SQ 0
          (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (node r))) *
        ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ
          (coneIndexLinearEquiv hG hi hν SQ (node r)) y
          ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) *
      (Qc r (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp) *
        negativeOrthantRegularizedIntegral (fun j => twistedPairingConeExponent hG hi hν D SQ ω
          (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
            (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
          (coneEdge hG hi hν D SQ hSQ SP j)) (Rc r)))

open Langlands.Analysis.Meromorphic in
/-- For fixed `T`, the closed form `pairTermValue` is meromorphic in `ω` in linear coordinates,
with domain of holomorphy `coneRegularSet SP (κ + conj κ' − 2ρ_Q)`. -/
theorem isMeromorphicInCoordinatesOn_pairTermValue (SP : Finset Roots) {ρ : Type} [Fintype ρ]
    (node : ρ → (Δf \ SQ : Finset Roots) → ℝ) (Qc : ρ → ((Δf \ SQ : Finset Roots) → ℝ) → ℂ)
    (Rc : ρ → MvPolynomial (Δf \ SQ : Finset Roots) ℂ) (cQ : ℝ≥0)
    (κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (ϕ ψ : Points → ℂ) (Tp : V T) :
    IsMeromorphicInCoordinatesOn
      (fun ω => pairTermValue hG hi hν D hK hρ SQ hSQ SP node Qc Rc cQ κ κ' ϕ ψ ω Tp)
      (coneRegularSet hG hi hν D SQ hSQ SP (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))) := by
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hsum := isMeromorphicInCoordinatesOn_sum' (Finset.univ : Finset ρ)
    (isOpenDenseInCoordinates_coneRegularSet hG hi hν D SQ hSQ SP
      (κ + parameterConj F ((𝓕).P Q[SQ]) κ' - (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ])))
    (fun r _ => isMeromorphicInCoordinatesOn_coneKernel hG hi hν D SQ hSQ SP
      (κ + parameterConj F ((𝓕).P Q[SQ]) κ' - (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
      (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp)
      (((cQ : ℝ) : ℂ) * (changeConst (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ))
          (coneEquiv (ArthurRelative.mixed_bijective hG hi D hν hSQ
            (coe_simpleFinset_subset hG hi)) (ArthurRelative.coneRootSet SQ Δf SP)) : ℂ) *
        (Complex.exp (-(twistedPairingConeExponent hG hi hν D SQ 0
            (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (node r))) *
          ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ
            (coneIndexLinearEquiv hG hi hν SQ (node r)) y
            ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) *
        Qc r (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp)) (Rc r))
  convert hsum using 1
  funext ω
  unfold pairTermValue
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **Polynomial exponential dependence of the closed form on `T`.** Suppose that on a set `C₀` of
truncation parameters the integrals `J_r(T)` of `splitPairing` at the nodes agree with functions
in `PE_{≤ l}(A)`. Then for every `ω` the closed form `T ↦ pairTermValue ω T` agrees on `C₀` with a
function in `PE_{≤ |ρ| l (2n+1)}(λ_ω ∘ t + A)`, where `λ_ω = twistedPairingConeExponent ω (κ + conj κ' − 2ρ_Q)`
and `t = weightCoordinates`. -/
theorem exists_isPolyExpWithin_pairTermValue (SP : Finset Roots) {ρ : Type} [Fintype ρ]
    (node : ρ → (Δf \ SQ : Finset Roots) → ℝ) (Qc : ρ → ((Δf \ SQ : Finset Roots) → ℝ) → ℂ)
    (Rc : ρ → MvPolynomial (Δf \ SQ : Finset Roots) ℂ) {n : ℕ}
    (hQc : ∀ r, Qc r ∈ polynomialFunctions ((Δf \ SQ : Finset Roots) → ℝ) (n + n)) (cQ : ℝ≥0)
    (κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (ϕ ψ : Points → ℂ)
    (ω : V T →ₗ[ℝ] ℂ) (C₀ : Set (V T)) {A : Set (V T →ₗ[ℝ] ℂ)} {l : ℕ}
    (hJ : ∀ r, ∃ q : V T → ℂ, Langlands.Analysis.IsPolyExpWithin A l q ∧ ∀ Tp ∈ C₀,
      ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ (coneIndexLinearEquiv hG hi hν SQ (node r)) y
        ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK)) = q Tp) :
    ∃ p : V T → ℂ,
      Langlands.Analysis.IsPolyExpWithin
        ((fun κ₁ => (twistedPairingConeExponent hG hi hν D SQ ω (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
            (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))).comp
          (ArthurRelative.weightCoordinates hG hi ν D SQ Δf) + κ₁) '' A)
        ((Finset.univ : Finset ρ).card * (l * (n + n + 1))) p ∧
      ∀ Tp ∈ C₀, pairTermValue hG hi hν D hK hρ SQ hSQ SP node Qc Rc cQ κ κ' ϕ ψ ω Tp = p Tp := by
  choose q hq hqe using hJ
  obtain ⟨a, ha⟩ : ∃ a : ρ → ℂ, a = fun r => ((cQ : ℝ) : ℂ) *
      (changeConst (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ))
        (coneEquiv (ArthurRelative.mixed_bijective hG hi D hν hSQ
          (coe_simpleFinset_subset hG hi)) (ArthurRelative.coneRootSet SQ Δf SP)) : ℂ) *
      Complex.exp (-(twistedPairingConeExponent hG hi hν D SQ 0
        (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (node r))) *
      negativeOrthantRegularizedIntegral (fun j => twistedPairingConeExponent hG hi hν D SQ ω
        (κ + parameterConj F ((𝓕).P Q[SQ]) κ' - (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
        (coneEdge hG hi hν D SQ hSQ SP j)) (Rc r) := ⟨_, rfl⟩
  have hterm : ∀ r, Langlands.Analysis.IsPolyExpWithin
      ((fun κ₁ => (twistedPairingConeExponent hG hi hν D SQ ω (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
          (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))).comp
        (ArthurRelative.weightCoordinates hG hi ν D SQ Δf) + κ₁) '' A) (l * (n + n + 1))
      (fun Tp => a r * (Complex.exp ((twistedPairingConeExponent hG hi hν D SQ ω
          (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
            (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))).comp
          (ArthurRelative.weightCoordinates hG hi ν D SQ Δf) Tp) *
        (Qc r ∘ ArthurRelative.weightCoordinates hG hi ν D SQ Δf) Tp * q r Tp)) :=
    fun r => ((hq r).exp_mul_polynomial_mul _
      (polynomialFunctions_comp_linear (ArthurRelative.weightCoordinates hG hi ν D SQ Δf)
        (hQc r))).const_mul (a r)
  refine ⟨_, Langlands.Analysis.IsPolyExpWithin.finset_sum Finset.univ fun r _ => hterm r,
    fun Tp hTp => ?_⟩
  unfold pairTermValue
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hqe r Tp hTp, ha]
  simp only [LinearMap.comp_apply, Function.comp_apply]
  ring

end Langlands.Global.ArthurTruncation
