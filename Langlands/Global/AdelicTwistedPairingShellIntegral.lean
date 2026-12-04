import Langlands.Global.AdelicTwistedPairingConvergence
import Langlands.Global.AdelicParabolicQuotientSplitIntegral
import Langlands.Global.AdelicRelativeTruncationGammaTermSplitIntegral
import Langlands.Analysis.PolynomialEvaluationSpanning

/-! # The `Q`-term of Lapid's twisted integral in split coordinates

For standard parabolic subgroups `Q ⊆ P` and automorphic forms `φ`, `ψ` on
`Q(F) U_Q(𝔸) \ G(𝔸)`, the integrand of the `Q`-term of Lapid's `I_P(φ, ψ, τ̂_P, T, ω)` is computed
at the points `b m κ` with `b` in the relative positive split component of `Q`, `m ∈ M_Q(𝔸)¹` and
`κ ∈ K`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace

variable {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν

/-- `τ_{P_1}^{P_2}(H)` only depends on the projection of `H` to `𝔞_{P_1}`. -/
theorem tau_congr_levelProjection {J₁ J₂ : Set Roots} (hJ₂ : J₂ ⊆ Δ) {H H' : V T}
    (h : levelProjection hG hi ν D J₁ H = levelProjection hG hi ν D J₁ H') :
    tau hG hi ν D J₁ J₂ H = tau hG hi ν D J₁ J₂ H' := by
  rw [tau_eq hG hi D J₁ hJ₂, tau_eq hG hi D J₁ hJ₂, h]

/-- `τ̂_{P_1} = τ̂_{P_1}^G` only depends on the projection of its argument to `𝔞_P`, for every
standard `P ⊆ P_1`. -/
theorem tauHat_congr_levelProjection (hν : IsGenericCocharacter i ν) {J J₁ : Set Roots}
    (hJ : J ⊆ J₁) (hJ₁ : J₁ ⊆ Δ) {H H' : V T}
    (h : levelProjection hG hi ν D J H = levelProjection hG hi ν D J H') :
    tauHat hG hi ν D J₁ Δ H = tauHat hG hi ν D J₁ Δ H' := by
  rw [tauHat_eq hG hi D J₁ subset_rfl, tauHat_eq hG hi D J₁ subset_rfl]
  have key : ∀ β ∈ Δ \ J₁, weight hG hi ν D Δ β H = weight hG hi ν D Δ β H' := by
    intro β hβ
    have hβJ : β ∉ J := fun hβJ => hβ.2 (hJ hβJ)
    rw [← weight_levelProjection_of_not_mem hG hi D hν (hJ.trans hJ₁) subset_rfl hβ.1 hβJ H,
      ← weight_levelProjection_of_not_mem hG hi D hν (hJ.trans hJ₁) subset_rfl hβ.1 hβJ H', h]
  have hiff : (∀ β ∈ Δ \ J₁, 0 < weight hG hi ν D Δ β H) ↔
      (∀ β ∈ Δ \ J₁, 0 < weight hG hi ν D Δ β H') :=
    forall₂_congr fun β hβ => by rw [key β hβ]
  by_cases hc : ∀ β ∈ Δ \ J₁, 0 < weight hG hi ν D Δ β H
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hc))]
  · simp only [hc, mt hiff.mpr hc, ↓reduceIte]

end Langlands.GroupScheme.ArthurRelative

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus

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

section SplitPoint

variable {SQ : Finset (characterLattice T)} (hSQ : SQ ⊆ simpleFinset ν hG hi)

set_option quotPrecheck false in
local notation "mG" => map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
set_option quotPrecheck false in
local notation "Bsplit" => relativePositiveSubgroup ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ]) ((𝓕).a Q[SQ])
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv Q[SQ]

include hSQ in
/-- **The height at a split point.** For `b` in the relative positive split component of `Q`,
`m ∈ M_Q(𝔸)¹` and `κ ∈ K`, the projection of `H_0(b m κ)` to `𝔞_Q` is the vector
`H_Q(b) = ∑_α y_α(b) (α^∨)_Q` of the coroot coordinates of `b`. -/
theorem levelProjection_height_splitPoint (b : Bsplit)
    (m : normOneSubgroup F ((𝓕).M Q[SQ])) {κ : Points} (hκ : κ ∈ K) :
    ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
        (height hi hK hρ ((𝓕).relativeSplitPoint Q[SQ] b * (mG m.val * κ))) =
      (𝓕).relativeSplitVector Q[SQ] (eB b) := by
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  have hπ := levelProjection_eq_family hG hi hν D hSQ
  have hH : height hi hK hρ ((𝓕).relativeSplitPoint Q[SQ] b * (mG m.val * κ)) =
      @HAdd.hAdd (V T) (V T) (V T) _ ((𝓕).relativeSplitVector Q[SQ] (eB b))
        (height hi hK hρ (mG m.val)) := by
    have h := (𝓕).minimalHeight_chart Q[SQ] hK𝓕 1 b m.val hκ
    rw [OneMemClass.coe_one, one_mul, mul_assoc] at h
    exact h
  have hv : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      ((𝓕).relativeSplitVector Q[SQ] (eB b)) = (𝓕).relativeSplitVector Q[SQ] (eB b) := by
    rw [hπ]
    exact (𝓕).levelProjection_relativeSplitVector Q[SQ] _
  have hw : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (height hi hK hρ (mG m.val)) = 0 := by
    rw [hπ]
    exact (𝓕).levelProjection_eq_zero_of_mem_corootSubspace Q[SQ]
      ((𝓕).minimalHeight_normOneLevi_mem Q[SQ] hK𝓕 m)
  rw [hH]
  exact (map_add _ _ _).trans (by rw [hv, hw]; exact add_zero _)

/-- **The integrand of the `Q`-term at a split point.** For `b` in the relative positive split
component of `Q`, `m ∈ M_Q(𝔸)¹` and `κ ∈ K`, with `v = H_Q(b)`:
`integrand(b m κ) = Λ^{T,Q}φ(b m κ) conj(Λ^{T,Q}ψ(b m κ)) e^{⟨ω, v⟩} τ_Q^P(v − T) τ̂_P(v − T)`. -/
theorem twistedPairingIntegrand_splitPoint {SP : Finset Roots} (hQP : SQ ⊆ SP)
    (hSP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ)
    (b : Bsplit) (m : normOneSubgroup F ((𝓕).M Q[SQ])) {κ : Points} (hκ : κ ∈ K) :
    twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
        ((𝓕).relativeSplitPoint Q[SQ] b * (mG m.val * κ)) =
      relativeTruncation hG hi D hK hρ SQ Tp φ ((𝓕).relativeSplitPoint Q[SQ] b * (mG m.val * κ)) *
          (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ
            ((𝓕).relativeSplitPoint Q[SQ] b * (mG m.val * κ))) *
        Complex.exp (ω ((𝓕).relativeSplitVector Q[SQ] (eB b))) *
        (ArthurRelative.tau hG hi ν D (SQ : Set Roots) (SP : Set Roots)
          (@HSub.hSub (V T) (V T) (V T) _ ((𝓕).relativeSplitVector Q[SQ] (eB b)) Tp) : ℂ) *
        (ArthurRelative.tauHat hG hi ν D (SP : Set Roots) Δ
          (@HSub.hSub (V T) (V T) (V T) _ ((𝓕).relativeSplitVector Q[SQ] (eB b)) Tp) : ℂ) := by
  have hSPΔ : (SP : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSP hβ)
  have hπ := levelProjection_height_splitPoint hG hi hν D hK hρ (hQP.trans hSP) b m hκ
  have hv : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      ((𝓕).relativeSplitVector Q[SQ] (eB b)) = (𝓕).relativeSplitVector Q[SQ] (eB b) := by
    rw [levelProjection_eq_family hG hi hν D (hQP.trans hSP)]
    exact (𝓕).levelProjection_relativeSplitVector Q[SQ] _
  have hπT : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (height hi hK hρ ((𝓕).relativeSplitPoint Q[SQ] b * (mG m.val * κ)) - Tp) =
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
        (@HSub.hSub (V T) (V T) (V T) _ ((𝓕).relativeSplitVector Q[SQ] (eB b)) Tp) :=
    (map_sub _ _ _).trans ((congrArg (fun z : V T =>
      z - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) Tp)
        (hπ.trans hv.symm)).trans (map_sub _ _ _).symm)
  unfold twistedPairingIntegrand
  rw [hπ, ArthurRelative.tau_congr_levelProjection hG hi D hSPΔ hπT,
    ArthurRelative.tauHat_congr_levelProjection hG hi D hν (Finset.coe_subset.mpr hQP) hSPΔ hπT]

end SplitPoint

section SplitOrbit

variable (SQ : Finset (characterLattice T))

set_option quotPrecheck false in
local notation "Bsplit" => relativePositiveSubgroup ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ]) ((𝓕).a Q[SQ])
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv Q[SQ]

/-- The logarithm in `Hom(X(P_Q), ℝ)` of the split point with coroot coordinates `x`: the image
of `H_Q = ∑_α x_α (α^∨)_Q`. -/
def splitLog : ((𝓕).relativeSimpleRoots Q[SQ] → ℝ) →ₗ[ℝ] RealCharacterDual F ((𝓕).P Q[SQ]) :=
  (toCharacterDual F i ν (Q[SQ]).1).comp ((𝓕).relativeSplitVector Q[SQ])

variable {SQ}

omit [Mono i.hom.hom.left] in
include hK hρ in
/-- **Split points lie in the positive split component.** The image in `G(𝔸)` of a point `b` of
the relative positive split component of `Q` is the image of a point `a` of the positive split
component of `P_Q`, whose logarithm is `splitLog` of the coroot coordinates of `b`. -/
theorem exists_positiveSplitComponent_splitPoint (b : Bsplit) :
    ∃ a : (𝓕).positiveSplitComponent Q[SQ],
      map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val = (𝓕).relativeSplitPoint Q[SQ] b ∧
      characterLog F ((𝓕).P Q[SQ]) a.val = splitLog hG hi hν SQ (eB b) := by
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  have h1 : map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) ((𝓕).relativeParabolicSplitPoint Q[SQ] b) =
      (𝓕).relativeSplitPoint Q[SQ] b := by
    rw [StandardParabolicFamily.relativeParabolicSplitPoint, ← map_comp_apply_of_hom]
    rfl
  refine ⟨⟨(𝓕).relativeParabolicSplitPoint Q[SQ] b,
    (𝓕).relativeParabolicSplitPoint_mem Q[SQ] b⟩, h1, ?_⟩
  change characterLog F ((𝓕).P Q[SQ]) ((𝓕).relativeParabolicSplitPoint Q[SQ] b) = _
  rw [characterLog_eq_toCharacterDual_height hG hi hν hK hρ Q[SQ], h1]
  exact congrArg (toCharacterDual F i ν (Q[SQ]).1)
    ((𝓕).minimalHeight_relativeSplitPoint Q[SQ] hK𝓕 b)

/-- **The product of two relatively truncated forms along the split component.** Suppose that
along the positive split component `A_Q` the relative truncations of `φ` and `ψ` have pure
exponents `κ`, `κ'`: `Λ^{T,Q}φ(a y) = a^κ p_y(log a)` and `Λ^{T,Q}ψ(a y) = a^{κ'} q_y(log a)` with
polynomials of degree at most `n`. Then for every `y` there is a polynomial `P` of degree at most
`2n` in the coroot coordinates `x` with
`Λ^{T,Q}φ(b(x) y) conj(Λ^{T,Q}ψ(b(x) y)) = e^{⟨κ + conj κ', log b(x)⟩} P(x)`,
`b(x)` the split point with coordinates `x`. -/
theorem exists_polynomial_relativeTruncation_mul_conj_splitPoint
    {κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])} {n : ℕ} (Tp : V T) {φ ψ : Points → ℂ}
    (hφ : ∀ y : Points, ∃ p ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P Q[SQ])) n,
      ∀ a : (𝓕).positiveSplitComponent Q[SQ],
        relativeTruncation hG hi D hK hρ SQ Tp φ
            (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val * y) =
          parameterPower F ((𝓕).P Q[SQ]) κ a.val * p (characterLog F ((𝓕).P Q[SQ]) a.val))
    (hψ : ∀ y : Points, ∃ q ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P Q[SQ])) n,
      ∀ a : (𝓕).positiveSplitComponent Q[SQ],
        relativeTruncation hG hi D hK hρ SQ Tp ψ
            (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val * y) =
          parameterPower F ((𝓕).P Q[SQ]) κ' a.val * q (characterLog F ((𝓕).P Q[SQ]) a.val))
    (y : Points) :
    ∃ P ∈ polynomialFunctions ((𝓕).relativeSimpleRoots Q[SQ] → ℝ) (n + n),
      ∀ x : (𝓕).relativeSimpleRoots Q[SQ] → ℝ,
        relativeTruncation hG hi D hK hρ SQ Tp φ
            ((𝓕).relativeSplitPoint Q[SQ] ((eB).symm x) * y) *
          (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ
            ((𝓕).relativeSplitPoint Q[SQ] ((eB).symm x) * y)) =
        Complex.exp (complexParameterPairing F ((𝓕).P Q[SQ])
          (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (splitLog hG hi hν SQ x)) * P x := by
  obtain ⟨p, hp, hpe⟩ := hφ y
  obtain ⟨q, hq, hqe⟩ := hψ y
  refine ⟨(p ∘ splitLog hG hi hν SQ) * fun x => (starRingEnd ℂ) ((q ∘ splitLog hG hi hν SQ) x),
    Langlands.Analysis.PolyExpLimit.mul_mem_pol
      (polynomialFunctions_comp_linear (splitLog hG hi hν SQ) hp)
      (polynomialFunctions_conj (polynomialFunctions_comp_linear (splitLog hG hi hν SQ) hq)),
    fun x => ?_⟩
  obtain ⟨a, ha1, ha2⟩ := exists_positiveSplitComponent_splitPoint hG hi hν hK hρ ((eB).symm x)
  rw [(eB).apply_symm_apply] at ha2
  rw [← ha1, hpe a, hqe a, map_mul, StandardParabolicFamily.conj_parameterPower, ha2]
  have hpow : parameterPower F ((𝓕).P Q[SQ]) κ a.val *
      parameterPower F ((𝓕).P Q[SQ]) (parameterConj F ((𝓕).P Q[SQ]) κ') a.val =
      Complex.exp (complexParameterPairing F ((𝓕).P Q[SQ])
        (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (splitLog hG hi hν SQ x)) := by
    simp only [parameterPower, map_add, LinearMap.add_apply, Complex.exp_add, ha2]
  rw [← hpow]
  simp only [Pi.mul_apply, Function.comp_apply]
  ring

end SplitOrbit

section SplitIntegral

local notation "Pᵣ[" J "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν J)

variable (SQ : Finset (characterLattice T))

set_option quotPrecheck false in
local notation "mG" => map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv Q[SQ]
set_option quotPrecheck false in
local notation "Nrad" => AdelicSubgroupPoints.adelicPoints F G
  (SubgroupFunctor.range ((𝓕).iU Q[SQ] ≫ (𝓕).p Q[SQ]))
set_option quotPrecheck false in
local notation "ΓQ" => parabolicRationalNormOneSubgroup ((𝓕).p Q[SQ])

/-- The cut-off `τ_Q^P(v − T) τ̂_P(v − T)` of the `Q`-term at `v = ∑_α x_α (α^∨)_Q`, as a function
of the coroot coordinates `x`. -/
def splitCutoff (SP : Finset (characterLattice T)) (Tp : V T)
    (x : (𝓕).relativeSimpleRoots Q[SQ] → ℝ) : ℂ :=
  (ArthurRelative.tau hG hi ν D (SQ : Set Roots) (SP : Set Roots)
      (@HSub.hSub (V T) (V T) (V T) _ ((𝓕).relativeSplitVector Q[SQ] x) Tp) : ℂ) *
    (ArthurRelative.tauHat hG hi ν D (SP : Set Roots) Δ
      (@HSub.hSub (V T) (V T) (V T) _ ((𝓕).relativeSplitVector Q[SQ] x) Tp) : ℂ)

/-- The product `Λ^{T,Q}φ(b(x) m κ) conj(Λ^{T,Q}ψ(b(x) m κ))` at the split point `b(x)` with coroot
coordinates `x`, as a function of `(m, κ) ∈ M_Q(𝔸)¹ × K`. -/
def splitPairing (Tp : V T) (φ ψ : Points → ℂ) (x : (𝓕).relativeSimpleRoots Q[SQ] → ℝ)
    (y : normOneSubgroup F ((𝓕).M Q[SQ]) × K) : ℂ :=
  relativeTruncation hG hi D hK hρ SQ Tp φ
      ((𝓕).relativeSplitPoint Q[SQ] ((eB).symm x) * (mG y.1.val * y.2.val)) *
    (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ
      ((𝓕).relativeSplitPoint Q[SQ] ((eB).symm x) * (mG y.1.val * y.2.val)))

variable {SQ}

/-- **The `Q`-term in split coordinates.** There is a constant `c > 0`, depending only on `Q`,
with the following property. Let `Q ⊆ P`, let `φ`, `ψ` be continuous functions on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` whose relative truncations have pure exponents `κ`, `κ'` and degree at most
`n` along `A_Q`, let the cut-off be nonzero on a nonempty open set of coroot coordinates, and let
the integrand of the `Q`-term be integrable on `Q(F) \ G(𝔸)¹` for the quotient of the Haar measure.
Then

* for every `x` the function `splitPairing … x` is integrable on `M_Q(𝔸)¹ × K`
  (`leviCompactMeasure`);
* its integral is `e^{⟨κ + conj κ', log b(x)⟩} P̄(x)` for a polynomial `P̄` of degree at most `2n`;
* the `Q`-term is
  `c ∫ δ(x) e^{⟨ω, v(x)⟩} τ_Q^P τ̂_P(v(x) − T) (∫ splitPairing … x) dx`. -/
theorem exists_twistedPairingIntegrand_splitIntegral (hSQ : SQ ⊆ simpleFinset ν hG hi) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ SP : Finset Roots, SQ ⊆ SP → SP ⊆ simpleFinset ν hG hi →
      ∀ (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (n : ℕ)
        (φ ψ : Points → ℂ), Continuous φ → Continuous ψ →
        IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
          ((𝓕).l Q[SQ])) φ →
        IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
          ((𝓕).l Q[SQ])) ψ →
        (∀ y : Points, ∃ p ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P Q[SQ])) n,
          ∀ a : (𝓕).positiveSplitComponent Q[SQ],
            relativeTruncation hG hi D hK hρ SQ Tp φ
                (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val * y) =
              parameterPower F ((𝓕).P Q[SQ]) κ a.val *
                p (characterLog F ((𝓕).P Q[SQ]) a.val)) →
        (∀ y : Points, ∃ q ∈ polynomialFunctions (RealCharacterDual F ((𝓕).P Q[SQ])) n,
          ∀ a : (𝓕).positiveSplitComponent Q[SQ],
            relativeTruncation hG hi D hK hρ SQ Tp ψ
                (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ]) a.val * y) =
              parameterPower F ((𝓕).P Q[SQ]) κ' a.val *
                q (characterLog F ((𝓕).P Q[SQ]) a.val)) →
        (∃ U : Set ((𝓕).relativeSimpleRoots Q[SQ] → ℝ), IsOpen U ∧ U.Nonempty ∧
          ∀ x ∈ U, splitCutoff hG hi hν D SQ SP Tp x ≠ 0) →
        Integrable (fun q : LeftCosetSpace ΓQ =>
            twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
              ((q.out : normOneSubgroup F G) : Points))
          (LeftCosetSpace.haarQuotientMeasure ΓQ (isDiscrete_parabolicRationalNormOneSubgroup _)) →
        (∀ x, Integrable (splitPairing hG hi hν D hK hρ SQ Tp φ ψ x)
          ((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) ∧
        (∃ Pbar ∈ polynomialFunctions ((𝓕).relativeSimpleRoots Q[SQ] → ℝ) (n + n), ∀ x,
          ∫ y, splitPairing hG hi hν D hK hρ SQ Tp φ ψ x y
              ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK)) =
            Complex.exp (complexParameterPairing F ((𝓕).P Q[SQ])
              (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (splitLog hG hi hν SQ x)) * Pbar x) ∧
        ∫ q : LeftCosetSpace ΓQ, twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
            ((q.out : normOneSubgroup F G) : Points)
            ∂(LeftCosetSpace.haarQuotientMeasure ΓQ
              (isDiscrete_parabolicRationalNormOneSubgroup _)) =
          (c : ℝ) * ∫ x, ((𝓕).relativeSplitCoordinateDensity Q[SQ] x).toReal *
            (Complex.exp (ω ((𝓕).relativeSplitVector Q[SQ] x)) *
              splitCutoff hG hi hν D SQ SP Tp x *
              ∫ y, splitPairing hG hi hν D hK hρ SQ Tp φ ψ x y
                ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) := by
  classical
  have hK𝓕 := isIwasawaCompact_familyBot hG hi hν hK
  obtain ⟨c, hc, hsplit⟩ := (𝓕).exists_integral_parabolicQuotient_eq_split Q[SQ] hK𝓕
  refine ⟨c, hc, fun SP hQP hSP Tp ω κ κ' n φ ψ hφc hψc hφinv hψinv hφ hψ hU hint => ?_⟩
  obtain ⟨U, hUo, hUne, hUcut⟩ := hU
  -- Measurability and invariance of the integrand.
  have hφU : ∀ S ⊆ SQ, ∀ g₀ ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)),
      ∀ g, φ (g₀ * g) = φ g :=
    fun S hS => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hS hφinv).2
  have hψU : ∀ S ⊆ SQ, ∀ g₀ ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)),
      ∀ g, ψ (g₀ * g) = ψ g :=
    fun S hS => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hS hψinv).2
  have hmeas := measurable_twistedPairingIntegrand hG hi hν D hK hρ hQP hSP Tp ω
    hφc.measurable hψc.measurable hφU hψU
  have hφP : ∀ a ∈ Pᵣ[(SQ : Set Roots)], ∀ x, φ ((a : Points) * x) = φ x :=
    fun a ha x => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ subset_rfl
      hφinv).1 a ((mem_parabolicRationalSubgroup_iff a).mp ha) x
  have hψP : ∀ a ∈ Pᵣ[(SQ : Set Roots)], ∀ x, ψ ((a : Points) * x) = ψ x :=
    fun a ha x => (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ subset_rfl
      hψinv).1 a ((mem_parabolicRationalSubgroup_iff a).mp ha) x
  have hinvP : ∀ g₀ ∈ rationalImage F ((𝓕).p Q[SQ]), ∀ x : Points,
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ (g₀ * x) =
        twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ x := by
    intro g₀ hg₀ x
    rw [rationalImage_familyParabolic hG hi hν hSQ] at hg₀
    exact twistedPairingIntegrand_rationalParabolic_mul hG hi hν D hK hρ hQP hSP Tp ω hφP hψP
      ⟨g₀, rationalImage_le_rationalSubgroup _ hg₀⟩ ((mem_parabolicRationalSubgroup_iff _).mpr hg₀)
      x
  have hinvN : ∀ (u : Nrad) (x : Points),
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ (u.val * x) =
        twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ x := by
    intro u x
    unfold twistedPairingIntegrand
    rw [relativeTruncation_familyRadical_mul hG hi hν D hK hρ subset_rfl hSQ Tp hφc hφinv u x,
      relativeTruncation_familyRadical_mul hG hi hν D hK hρ subset_rfl hSQ Tp hψc hψinv u x,
      height_familyRadical_mul hG hi hν hK hρ u x]
  obtain ⟨hae, heq⟩ := hsplit _ hmeas hinvP hinvN hint
  -- The integrand at the split points.
  have hpt : ∀ (x : (𝓕).relativeSimpleRoots Q[SQ] → ℝ)
      (y : normOneSubgroup F ((𝓕).M Q[SQ]) × K),
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
          ((𝓕).relativeSplitPoint Q[SQ] ((eB).symm x) * (mG y.1.val * y.2.val)) =
        splitPairing hG hi hν D hK hρ SQ Tp φ ψ x y *
          (Complex.exp (ω ((𝓕).relativeSplitVector Q[SQ] x)) *
            splitCutoff hG hi hν D SQ SP Tp x) := by
    intro x y
    rw [twistedPairingIntegrand_splitPoint hG hi hν D hK hρ hQP hSP Tp ω φ ψ ((eB).symm x) y.1
      y.2.property, (eB).apply_symm_apply]
    unfold splitPairing splitCutoff
    ring
  -- The polynomial structure and integrability at every point.
  have hG' : ∀ y : normOneSubgroup F ((𝓕).M Q[SQ]) × K,
      ∃ P ∈ polynomialFunctions ((𝓕).relativeSimpleRoots Q[SQ] → ℝ) (n + n), ∀ x,
        splitPairing hG hi hν D hK hρ SQ Tp φ ψ x y =
          Complex.exp (complexParameterPairing F ((𝓕).P Q[SQ])
            (κ + parameterConj F ((𝓕).P Q[SQ]) κ') (splitLog hG hi hν SQ x)) * P x :=
    fun y => exists_polynomial_relativeTruncation_mul_conj_splitPoint hG hi hν D hK hρ Tp hφ hψ
      (mG y.1.val * y.2.val)
  have hae' : ∀ᵐ x ∂(volume : Measure ((𝓕).relativeSimpleRoots Q[SQ] → ℝ)), x ∈ U →
      Integrable (splitPairing hG hi hν D hK hρ SQ Tp φ ψ x)
        ((𝓕).leviCompactMeasure Q[SQ] hK𝓕) := by
    filter_upwards [hae] with x hx hxU
    have hC : Complex.exp (ω ((𝓕).relativeSplitVector Q[SQ] x)) *
        splitCutoff hG hi hν D SQ SP Tp x ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (hUcut x hxU)
    have he : splitPairing hG hi hν D hK hρ SQ Tp φ ψ x = fun y =>
        twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
          ((𝓕).relativeSplitPoint Q[SQ] ((eB).symm x) * (mG y.1.val * y.2.val)) *
        (Complex.exp (ω ((𝓕).relativeSplitVector Q[SQ] x)) *
          splitCutoff hG hi hν D SQ SP Tp x)⁻¹ := by
      funext y
      rw [hpt x y, mul_assoc, mul_inv_cancel₀ hC, mul_one]
    rw [he]
    exact hx.mul_const _
  obtain ⟨hall, Pbar, hPbar, hPe⟩ :=
    Langlands.Analysis.integrable_and_integral_of_polynomial_family
      (volume : Measure ((𝓕).relativeSimpleRoots Q[SQ] → ℝ))
      ((𝓕).leviCompactMeasure Q[SQ] hK𝓕) hG' hUo hUne hae'
  refine ⟨hall, ⟨Pbar, hPbar, hPe⟩, ?_⟩
  rw [heq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hpt x]
  rw [integral_mul_const]
  ring

end SplitIntegral

end Langlands.Global.ArthurTruncation
