import Langlands.Global.AdelicTwistedPairingExponentIdentity
import Langlands.Analysis.PolynomialExponentialSpace

/-! # The `Q`-term of Lapid's twisted integral for a pair of isotypic forms

For standard parabolic subgroups `Q ⊆ P` and automorphic forms `ϕ`, `ψ` on `Q(F) U_Q(𝔸) \ G(𝔸)`
with pure exponents `κ`, `κ'` along `A_Q`, the closed form `pairTermValue` of the module
`Langlands.Global.AdelicTwistedPairingConeTerm` is the `Q`-term of `I_P(ϕ, ψ, τ̂_P, T, ω)` on a
region `Re ⟨ω, α^∨⟩ < −C` (`pairTerm_convergent`), and it is polynomial exponential in `T`
(`pairTerm_isPolyExpWithin`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus
  AdelicSiegelFactors Langlands.LinearAlgebra.RationalSpan Langlands.Analysis.ConeIntegral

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
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "Δf" => simpleFinset ν hG hi

variable (SQ : Finset (characterLattice T)) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))

set_option quotPrecheck false in
local notation "mG" => map F ((𝓕).M Q[SQ]) G ((𝓕).l Q[SQ] ≫ (𝓕).p Q[SQ])
set_option quotPrecheck false in
local notation "M₁" => normOneSubgroup F ((𝓕).M Q[SQ])
set_option quotPrecheck false in
local notation "ΓM" => rationalNormOneSubgroup F ((𝓕).M Q[SQ])

/-- **Lapid's formula (11) for the Levi subgroup of `Q`**, with threshold `c₁` and bounds
`b`, `n`, `l`: the conclusion of `RelativeTruncatedInnerProductPolyExpStatement` for the standard
parabolic `Q` (`Δ_0^Q = SQ`) and the canonical Haar measure of `M_Q(𝔸)¹`. -/
def LeviElevenAt (c₁ : ℝ) (b n l : ℕ) : Prop :=
  ∀ (φ ψ : Points → ℂ), (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ →
    (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ →
  ∀ (k k' : Idx → ℕ), (∀ S, k S ≤ b) → (∀ S, k' S ≤ b) →
  ∀ (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S))
    (f : ∀ S : Idx, Fin (k S) → Points → ℂ) (f' : ∀ S : Idx, Fin (k' S) → Points → ℂ),
    (∀ S, S ≤ Q[SQ] → ∀ j, (𝓕).HasPolynomialOrbit S (lam S j) n (f S j)) →
    (∀ S, S ≤ Q[SQ] → ∀ j, (𝓕).HasPolynomialOrbit S (lam' S j) n (f' S j)) →
    (∀ S, S ≤ Q[SQ] → (𝓕).constantTerm S φ = ∑ j, f S j) →
    (∀ S, S ≤ Q[SQ] → (𝓕).constantTerm S ψ = ∑ j, f' S j) →
  ∀ g : Points, ∃ P : V T → ℂ,
    Langlands.Analysis.IsPolyExpWithin
      {ℓ | ∃ (S : Idx) (_ : S ≤ Q[SQ]) (j : Fin (k S)) (j' : Fin (k' S)),
        ℓ = relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) S (lam S j)
          (lam' S j')} l P ∧
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₁ < eval T α Tp) →
      ∫ q, relativeTruncation hG hi D hK hρ SQ Tp φ (mG (q.out : M₁) * g) *
          (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ (mG (q.out : M₁) * g))
        ∂(LeftCosetSpace.discreteQuotientMeasure ΓM
          (isDiscrete_rationalNormOneSubgroup F ((𝓕).M Q[SQ])) (Measure.haar : Measure M₁)) =
        P Tp

/-- **Rapid decay of the relative truncations along `Q`** beyond the threshold `c₂`: the
conclusion of `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` for the standard
parabolic `Q` (`Δ_0^Q = SQ`). -/
def RelativeDecayAt (c₂ : ℝ) : Prop :=
  ∀ φ' : Points → ℂ, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ' →
  ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₂ < eval T α Tp) →
  ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
    ratSpan (S : Set Roots) = ⊤ →
  ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
    (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
    (∀ β ∈ SQ, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
    ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SQ Tp φ' (positiveTorusMap F i a * c)‖ ≤
      B * Real.exp (r * R) *
        Real.exp (-(n : ℝ) * ∑ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a)))

variable (hSQ : SQ ⊆ simpleFinset ν hG hi)

/-- **The `Q`-term of a pair of isotypic forms on the region of convergence.** Let `ϕ`, `ψ` be
automorphic on `Q(F) U_Q(𝔸) \ G(𝔸)` with constant terms along `Q` that are sums of functions with
polynomial orbits of degree at most `n` for the exponents `κ`, `κ'`, and let `T` be beyond the
decay threshold. There is `C ≥ 0` such that for `Re ⟨ω, α^∨⟩ < −C` (all simple `α`): the functions
`splitPairing … x` are integrable for every `x`, the integrand of the `Q`-term is integrable on
`Q(F) \ G(𝔸)¹` for the quotient measure of `μ₁`, and its integral is the Haar scalar factor of
`μ₁` times `pairTermValue`. -/
theorem pairTerm_convergent {SP : Finset Roots} (hQP : SQ ⊆ SP) (hSP : SP ⊆ Δf)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure] {c₀ : ℝ}
    (HD : RelativeDecayAt hG hi hν D hK hρ SQ rho hsmooth Kinf c₀)
    {n : ℕ} {ρ : Type} [Fintype ρ] {node : ρ → (Δf \ SQ : Finset Roots) → ℝ}
    {Qc : ρ → ((Δf \ SQ : Finset Roots) → ℝ) → ℂ}
    {Rc : ρ → MvPolynomial (Δf \ SQ : Finset Roots) ℂ}
    (hdata : IsTranslatedConeData
      (ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi))
      (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ)) (ArthurRelative.coneRootSet SQ Δf SP)
      (n + n) node Qc Rc)
    {κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])} {ϕ ψ : Points → ℂ}
    (hϕ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ϕ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ)
    {m m' : ℕ} {g : Fin m → Points → ℂ} {g' : Fin m' → Points → ℂ}
    (hg : ∀ j, (𝓕).HasPolynomialOrbit Q[SQ] κ n (g j))
    (hgc : (𝓕).constantTerm Q[SQ] ϕ = ∑ j, g j)
    (hg' : ∀ j, (𝓕).HasPolynomialOrbit Q[SQ] κ' n (g' j))
    (hgc' : (𝓕).constantTerm Q[SQ] ψ = ∑ j, g' j)
    (Tp : V T) (hTp : ∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ negativeCorootParameters ν D C,
      (∀ x, Integrable (splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ x)
        ((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK))) ∧
      Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)) =>
          twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ
            ((q.out : normOneSubgroup F G) : Points))
        (parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) ∧
      ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)),
          twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ
            ((q.out : normOneSubgroup F G) : Points)
          ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) =
        Measure.haarScalarFactor μ₁ (Measure.haar : Measure (normOneSubgroup F G)) •
          pairTermValue hG hi hν D hK hρ SQ hSQ SP node Qc Rc
            (coneTermConstant hG hi hν D hK hρ SQ hSQ) κ κ' ϕ ψ ω Tp := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integrable_twistedPairingIntegrand_of_automorphicOn hG hi hν D hK
    hρ rho hsmooth Kinf μ₁ hQP hSP Tp (fun φ' hφ' => HD φ' hφ' Tp hTp) hϕ hψ
  obtain ⟨C₂, -, h₂⟩ := exists_integrable_twistedPairingIntegrand_of_automorphicOn hG hi hν D hK
    hρ rho hsmooth Kinf (Measure.haar : Measure (normOneSubgroup F G)) hQP hSP Tp
    (fun φ' hφ' => HD φ' hφ' Tp hTp) hϕ hψ
  clear HD
  refine ⟨max C₁ (max C₂ (∑ α, |(twistedPairingConeExponent hG hi hν D SQ 0
    (κ + parameterConj F ((𝓕).P Q[SQ]) κ' - (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
    (bvec α)).re|)), le_max_of_le_left hC₁, fun ω hω => ?_⟩
  have hω₁ : ω ∈ negativeCorootParameters ν D C₁ :=
    fun α => (hω α).trans_le (neg_le_neg (le_max_left _ _))
  have hω₂ : ω ∈ negativeCorootParameters ν D C₂ :=
    fun α => (hω α).trans_le (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _)))
  have hz := re_twistedPairingConeExponent_coneEdge_pos hG hi hν D SQ hSQ SP
    (κ + parameterConj F ((𝓕).P Q[SQ]) κ' - (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))
    ((le_max_right _ _).trans (le_max_right C₁ _)) hω
  have hL5 := integral_parabolicNormOneQuotientMeasure_eq hG hi hν hSQ μ₁
    (fun x : normOneSubgroup F G => twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ
      (x : Points))
  have hHaar := hL5.2.1 (h₂ ω hω₂)
  obtain ⟨hall, heq⟩ := twistedPairing_coneTerm_spec hG hi hν D hK hρ SQ hSQ SP hQP hSP n ρ node
    Qc Rc hdata Tp ω κ κ' ϕ ψ hϕ.2.1.1 hψ.2.1.1 hϕ.1 hψ.1
    (fun y => exists_pureOrbit_relativeTruncation hG hi hν D hK hρ hSQ Tp hϕ.2.1.1 hϕ.1 hg hgc y)
    (fun y => exists_pureOrbit_relativeTruncation hG hi hν D hK hρ hSQ Tp hψ.2.1.1 hψ.1 hg'
      hgc' y) hz hHaar
  refine ⟨hall, h₁ ω hω₁, ?_⟩
  rw [hL5.2.2, heq]
  rfl

/-- **Polynomial exponential dependence on `T` for a pair of forms.** Let `ϕ`, `ψ` be automorphic
on `Q(F) U_Q(𝔸) \ G(𝔸)` with constant-term expansions along the standard `S ⊆ Q` of at most `b`
terms of degree at most `n`, assume formula (11) for the Levi of `Q` with budget `l₁`, and assume
that the functions `splitPairing … x` are integrable for `T` beyond the threshold. Then for every
`ω` the closed form `T ↦ pairTermValue ω T` agrees beyond the threshold with a polynomial
exponential function whose exponents are `twistedPairingConeExponent ω (κ + conj κ' − 2ρ_Q) ∘ t` plus the
exponents of formula (11). -/
theorem pairTerm_isPolyExpWithin (SP : Finset Roots) {c₀ : ℝ} {b n l₁ : ℕ}
    (H11 : LeviElevenAt hG hi hν D hK hρ SQ rho hsmooth Kinf c₀ b n l₁)
    {ρ : Type} [Fintype ρ] (node : ρ → (Δf \ SQ : Finset Roots) → ℝ)
    (Qc : ρ → ((Δf \ SQ : Finset Roots) → ℝ) → ℂ)
    (Rc : ρ → MvPolynomial (Δf \ SQ : Finset Roots) ℂ)
    (hQc : ∀ r, Qc r ∈ polynomialFunctions ((Δf \ SQ : Finset Roots) → ℝ) (n + n)) (cQ : ℝ≥0)
    (κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) {ϕ ψ : Points → ℂ}
    (hϕ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ϕ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ)
    (k k' : Idx → ℕ) (hk : ∀ S, k S ≤ b) (hk' : ∀ S, k' S ≤ b)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S))
    (f : ∀ S : Idx, Fin (k S) → Points → ℂ) (f' : ∀ S : Idx, Fin (k' S) → Points → ℂ)
    (hf : ∀ S, S ≤ Q[SQ] → ∀ j, (𝓕).HasPolynomialOrbit S (lam S j) n (f S j))
    (hf' : ∀ S, S ≤ Q[SQ] → ∀ j, (𝓕).HasPolynomialOrbit S (lam' S j) n (f' S j))
    (hct : ∀ S, S ≤ Q[SQ] → (𝓕).constantTerm S ϕ = ∑ j, f S j)
    (hct' : ∀ S, S ≤ Q[SQ] → (𝓕).constantTerm S ψ = ∑ j, f' S j)
    (hint : ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
      ∀ x, Integrable (splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ x)
        ((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK)))
    (ω : V T →ₗ[ℝ] ℂ) :
    ∃ p : V T → ℂ,
      Langlands.Analysis.IsPolyExpWithin
        ((fun κ₁ => (twistedPairingConeExponent hG hi hν D SQ ω (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
            (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))).comp
          (ArthurRelative.weightCoordinates hG hi ν D SQ Δf) + κ₁) ''
          {ℓ | ∃ (S : Idx) (_ : S ≤ Q[SQ]) (j : Fin (k S)) (j' : Fin (k' S)),
            ℓ = relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) S
              (lam S j) (lam' S j')})
        ((Finset.univ : Finset ρ).card *
          ((Nat.card Idx * (b * b) * (l₁ + 1)) * (n + n + 1))) p ∧
      ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
        pairTermValue hG hi hν D hK hρ SQ hSQ SP node Qc Rc cQ κ κ' ϕ ψ ω Tp = p Tp := by
  have hfin : Finite Idx :=
    ((𝓕).maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots (𝓕).i
      (𝓕).ν).finite_subsets.to_subtype
  let _ : Fintype Idx := Fintype.ofFinite _
  -- the exponents of formula (11), indexed by a finite type
  let ell : (Σ S : {S : Idx // S ≤ Q[SQ]}, Fin (k S.1) × Fin (k' S.1)) → (V T →ₗ[ℝ] ℂ) :=
    fun x => relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) x.1.1
      (lam x.1.1 x.2.1) (lam' x.1.1 x.2.2)
  have hA : {ℓ | ∃ (S : Idx) (_ : S ≤ Q[SQ]) (j : Fin (k S)) (j' : Fin (k' S)),
      ℓ = relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) S
        (lam S j) (lam' S j')} = Set.range ell := by
    ext ℓ
    constructor
    · rintro ⟨S, hS, j, j', rfl⟩
      exact ⟨⟨⟨S, hS⟩, j, j'⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1.1, x.1.2, x.2.1, x.2.2, rfl⟩
  have hcard : Fintype.card (Σ S : {S : Idx // S ≤ Q[SQ]}, Fin (k S.1) × Fin (k' S.1)) ≤
      Nat.card Idx * (b * b) := by
    rw [Fintype.card_sigma, Nat.card_eq_fintype_card]
    calc ∑ S : {S : Idx // S ≤ Q[SQ]}, Fintype.card (Fin (k S.1) × Fin (k' S.1))
        ≤ ∑ _S : {S : Idx // S ≤ Q[SQ]}, b * b := Finset.sum_le_sum fun S _ => by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          exact Nat.mul_le_mul (hk S.1) (hk' S.1)
      _ = Fintype.card {S : Idx // S ≤ Q[SQ]} * (b * b) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ Fintype.card Idx * (b * b) := Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have hFD := Langlands.Analysis.finiteDimensional_polyExpSpace ell l₁
  have H11' : ∀ g₀ : Points, ∃ P ∈ Langlands.Analysis.polyExpSpace ell l₁,
      ∀ Tp ∈ {Tp : V T | ∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp},
      ∫ q, relativeTruncation hG hi D hK hρ SQ Tp ϕ (mG (q.out : M₁) * g₀) *
          (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ (mG (q.out : M₁) * g₀))
        ∂(LeftCosetSpace.discreteQuotientMeasure ΓM
          (isDiscrete_rationalNormOneSubgroup F ((𝓕).M Q[SQ])) (Measure.haar : Measure M₁)) =
        P Tp := by
    intro g₀
    obtain ⟨P, hP, hPe⟩ := H11 ϕ ψ hϕ hψ k k' hk hk' lam lam' f f' hf hf' hct hct' g₀
    rw [hA] at hP
    exact ⟨P, Langlands.Analysis.mem_polyExpSpace_of_isPolyExpWithin subset_rfl hP
      (Nat.le_succ l₁), fun Tp hTp => hPe Tp hTp⟩
  clear H11
  have hJ : ∀ r, ∃ q : V T → ℂ, Langlands.Analysis.IsPolyExpWithin
      {ℓ | ∃ (S : Idx) (_ : S ≤ Q[SQ]) (j : Fin (k S)) (j' : Fin (k' S)),
        ℓ = relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) S
          (lam S j) (lam' S j')} (Nat.card Idx * (b * b) * (l₁ + 1)) q ∧
      ∀ Tp ∈ {Tp : V T | ∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp},
        ∫ y, splitPairing hG hi hν D hK hρ SQ Tp ϕ ψ
          (coneIndexLinearEquiv hG hi hν SQ (node r)) y
          ∂((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK)) = q Tp := by
    intro r
    obtain ⟨q, hqU, hq⟩ := exists_mem_eq_integral_splitPairing hG hi hν D hK hρ hSQ
      (Langlands.Analysis.polyExpSpace ell l₁)
      {Tp : V T | ∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp} hϕ.2.1.1 hψ.2.1.1 hϕ.1 hψ.1
      H11' (coneIndexLinearEquiv hG hi hν SQ (node r)) (fun Tp hTp => hint Tp hTp _)
    refine ⟨q, ?_, hq⟩
    rw [hA]
    exact (Langlands.Analysis.isPolyExpWithin_of_mem_polyExpSpace hqU).mono_bound
      (Nat.mul_le_mul_right _ hcard)
  exact exists_isPolyExpWithin_pairTermValue hG hi hν D hK hρ SQ hSQ SP node Qc Rc hQc cQ κ κ' ϕ ψ
    ω {Tp : V T | ∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp} hJ

/-- The restrictions to the split component of `Q` of the exponents `λ_{Q,j}` of a family along
`Q`. -/
def restrictedLabels (k : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S)) :
    Finset (ComplexCharacterParameter F ((𝓕).P Q[SQ])) :=
  Finset.univ.image fun j : Fin (k Q[SQ]) =>
    (𝓕).nestedExponentRestrict (le_refl Q[SQ]) (lam Q[SQ] j)

/-- The parameters `ω` regular for the `Q`-term: those in `coneRegularSet SP (κ + conj κ' − 2ρ_Q)`
for all restricted labels `κ`, `κ'` of the two families. -/
def qRegularSet (SP : Finset Roots) (k k' : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S)) :
    Set (V T →ₗ[ℝ] ℂ) :=
  ⋂ x : (restrictedLabels hG hi hν SQ k lam) × (restrictedLabels hG hi hν SQ k' lam'),
    coneRegularSet hG hi hν D SQ hSQ SP (x.1.1 + parameterConj F ((𝓕).P Q[SQ]) x.2.1 -
      (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))

open Langlands.Analysis.Meromorphic in
theorem isOpenDenseInCoordinates_qRegularSet (SP : Finset Roots) (k k' : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S)) :
    IsOpenDenseInCoordinates (qRegularSet hG hi hν D SQ hSQ SP k k' lam lam') :=
  IsOpenDenseInCoordinates.iInter fun _ => isOpenDenseInCoordinates_coneRegularSet hG hi hν D SQ
    hSQ SP _

theorem qRegularSet_subset (SP : Finset Roots) (k k' : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S))
    {κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])}
    (hκ : κ ∈ restrictedLabels hG hi hν SQ k lam) (hκ' : κ' ∈ restrictedLabels hG hi hν SQ k' lam') :
    qRegularSet hG hi hν D SQ hSQ SP k k' lam lam' ⊆
      coneRegularSet hG hi hν D SQ hSQ SP (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ])) :=
  fun _ hω => Set.mem_iInter.mp hω ⟨⟨κ, hκ⟩, ⟨κ', hκ'⟩⟩

open Langlands.Analysis.Meromorphic in
/-- **The `Q`-term of `I_P(ϕ, ψ, τ̂_P, T, ω)` in closed form.** Let `Q ⊆ P`, let `ϕ`, `ψ` be
automorphic on `Q(F) U_Q(𝔸) \ G(𝔸)` with `ϕ = ∑_j f_{Q,j}`, `ψ = ∑_j f'_{Q,j}` and constant terms
`ϕ_S = ∑_{j < k_S} f_{S,j}`, `ψ_S = ∑_{j < k'_S} f'_{S,j}` along the standard `S ⊆ Q`
(`k_S, k'_S ≤ b`, polynomial orbits of degree at most `n` for exponents `λ_{S,j}`, `λ'_{S,j}`).
Assume the decay of relative truncations and formula (11) for the Levi of `Q` beyond the threshold
`c₀`. Then there is a function `M(ω, T)` such that: `M(·, T)` is meromorphic in linear coordinates
with domain of holomorphy `qRegularSet`; for `T` beyond `c₀` the `Q`-term converges absolutely and
equals `M(ω, T)` on a region `Re ⟨ω, α^∨⟩ < −C`; and for every `ω`, `T ↦ M(ω, T)` agrees beyond
`c₀` with a polynomial exponential function with exponents
`ω(T_Q − T_G) + ⟨λ_{S,j} + conj λ'_{S,j'} − 2ρ_S, (T − T_G)_S⟩`, `S ⊆ Q`. -/
theorem exists_qTerm {SP : Finset Roots} (hQP : SQ ⊆ SP) (hSP : SP ⊆ Δf)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure] {c₀ : ℝ}
    (HD : RelativeDecayAt hG hi hν D hK hρ SQ rho hsmooth Kinf c₀) {b n l₁ : ℕ}
    (H11 : LeviElevenAt hG hi hν D hK hρ SQ rho hsmooth Kinf c₀ b n l₁)
    {ρ : Type} [Fintype ρ] {node : ρ → (Δf \ SQ : Finset Roots) → ℝ}
    {Qc : ρ → ((Δf \ SQ : Finset Roots) → ℝ) → ℂ}
    {Rc : ρ → MvPolynomial (Δf \ SQ : Finset Roots) ℂ}
    (hdata : IsTranslatedConeData
      (ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi))
      (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ)) (ArthurRelative.coneRootSet SQ Δf SP)
      (n + n) node Qc Rc)
    (k k' : Idx → ℕ) (hk : ∀ S, k S ≤ b) (hk' : ∀ S, k' S ≤ b)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S))
    {ϕ ψ : Points → ℂ} (hϕ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ϕ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ)
    (f : ∀ S : Idx, Fin (k S) → Points → ℂ) (f' : ∀ S : Idx, Fin (k' S) → Points → ℂ)
    (hf : ∀ S, S ≤ Q[SQ] → ∀ j, (𝓕).HasPolynomialOrbit S (lam S j) n (f S j))
    (hf' : ∀ S, S ≤ Q[SQ] → ∀ j, (𝓕).HasPolynomialOrbit S (lam' S j) n (f' S j))
    (hct : ∀ S, S ≤ Q[SQ] → (𝓕).constantTerm S ϕ = ∑ j, f S j)
    (hct' : ∀ S, S ≤ Q[SQ] → (𝓕).constantTerm S ψ = ∑ j, f' S j)
    (hsum : ϕ = ∑ j, f Q[SQ] j) (hsum' : ψ = ∑ j, f' Q[SQ] j) :
    ∃ M : (V T →ₗ[ℝ] ℂ) → V T → ℂ,
      (∀ Tp : V T, IsMeromorphicInCoordinatesOn (fun ω => M ω Tp)
        (qRegularSet hG hi hν D SQ hSQ SP k k' lam lam')) ∧
      (∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ negativeCorootParameters ν D C,
          Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)) =>
              twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ
                ((q.out : normOneSubgroup F G) : Points))
            (parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) ∧
          ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)),
              twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ
                ((q.out : normOneSubgroup F G) : Points)
              ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) = M ω Tp) ∧
      ∀ ω₀ : V T →ₗ[ℝ] ℂ, ∃ p : V T → ℂ,
        Langlands.Analysis.IsPolyExpWithin
          {ℓ | ∃ (S : Idx) (_ : S ≤ Q[SQ]) (j : Fin (k S)) (j' : Fin (k' S)),
            ℓ = ω₀.comp (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) -
                ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν)) +
              truncatedInnerProductExponent F i ν hG hi hν D S (lam S j) (lam' S j')}
          (b * (b * ((Finset.univ : Finset ρ).card *
            ((Nat.card Idx * (b * b) * (l₁ + 1)) * (n + n + 1))))) p ∧
        ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) → M ω₀ Tp = p Tp := by
  obtain ⟨ϕκ, kκ, lamκ, fκ, hϕκ, hkκ, hfκ, hctκ, hlabκ, hpureκ, hϕdec⟩ :=
    (𝓕).exists_isotypicDecomposition hsmooth Kinf rho hϕ n k lam f hf hct hsum
  obtain ⟨ψκ, kκ', lamκ', fκ', hψκ, hkκ', hfκ', hctκ', hlabκ', hpureκ', hψdec⟩ :=
    (𝓕).exists_isotypicDecomposition hsmooth Kinf rho hψ n k' lam' f' hf' hct' hsum'
  clear hsum hsum' hct hct' hf hf' hϕ hψ
  choose mκ gκ hgκ hgcκ using hpureκ
  choose mκ' gκ' hgκ' hgcκ' using hpureκ'
  have hconv := fun (κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (Tp : V T)
      (hTp : ∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) =>
    pairTerm_convergent hG hi hν D hK hρ SQ rho hsmooth Kinf hSQ hQP hSP μ₁ HD hdata (hϕκ κ)
      (hψκ κ') (hgκ κ) (hgcκ κ) (hgκ' κ') (hgcκ' κ') Tp hTp
  clear HD hgκ hgcκ hgκ' hgcκ'
  have hint : ∀ (κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (Tp : V T),
      (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
      ∀ x, Integrable (splitPairing hG hi hν D hK hρ SQ Tp (ϕκ κ) (ψκ κ') x)
        ((𝓕).leviCompactMeasure Q[SQ] (isIwasawaCompact_familyBot hG hi hν hK)) := by
    intro κ κ' Tp hTp
    obtain ⟨C, -, hC⟩ := hconv κ κ' Tp hTp
    obtain ⟨ω, hω⟩ := negativeCorootParameters_nonempty hG hi hν D C
    exact (hC ω hω).1
  have hcard : (restrictedLabels hG hi hν SQ k lam).card ≤ b :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hk _)
  have hcard' : (restrictedLabels hG hi hν SQ k' lam').card ≤ b :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hk' _)
  refine ⟨fun ω Tp => ∑ κ ∈ restrictedLabels hG hi hν SQ k lam,
    ∑ κ' ∈ restrictedLabels hG hi hν SQ k' lam',
      pairTermValue hG hi hν D hK hρ SQ hSQ SP node Qc Rc
        (coneTermConstant hG hi hν D hK hρ SQ hSQ) κ κ' (ϕκ κ) (ψκ κ') ω Tp *
      (((Measure.haarScalarFactor μ₁ (Measure.haar : Measure (normOneSubgroup F G)) : ℝ≥0) : ℝ) :
        ℂ), fun Tp => ?_, fun Tp hTp => ?_, fun ω₀ => ?_⟩
  · have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
    have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
    have hU := isOpenDenseInCoordinates_qRegularSet hG hi hν D SQ hSQ SP k k' lam lam'
    exact isMeromorphicInCoordinatesOn_sum' _ hU fun κ hκ =>
      isMeromorphicInCoordinatesOn_sum' _ hU fun κ' hκ' =>
        ((isMeromorphicInCoordinatesOn_pairTermValue hG hi hν D hK hρ SQ hSQ SP node Qc Rc _ κ κ'
          (ϕκ κ) (ψκ κ') Tp).mono' hU
            (qRegularSet_subset hG hi hν D SQ hSQ SP k k' lam lam' hκ hκ')).mul_const' hU _
  · clear hint H11
    choose C hC0 hC using fun κ κ' => hconv κ κ' Tp hTp
    clear hconv
    refine ⟨∑ κ ∈ restrictedLabels hG hi hν SQ k lam,
      ∑ κ' ∈ restrictedLabels hG hi hν SQ k' lam', C κ κ',
      Finset.sum_nonneg fun κ _ => Finset.sum_nonneg fun κ' _ => hC0 κ κ', fun ω hω => ?_⟩
    have hmem : ∀ κ ∈ restrictedLabels hG hi hν SQ k lam,
        ∀ κ' ∈ restrictedLabels hG hi hν SQ k' lam',
        ω ∈ negativeCorootParameters ν D (C κ κ') := by
      intro κ hκ κ' hκ' α
      refine (hω α).trans_le (neg_le_neg ?_)
      exact (Finset.single_le_sum (f := fun κ' => C κ κ') (fun κ' _ => hC0 κ κ') hκ').trans
        (Finset.single_le_sum (f := fun κ => ∑ κ' ∈ restrictedLabels hG hi hν SQ k' lam', C κ κ')
          (fun κ _ => Finset.sum_nonneg fun κ' _ => hC0 κ κ') hκ)
    have hfun : ∀ x : Points, twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ϕ ψ x =
        ∑ κ ∈ restrictedLabels hG hi hν SQ k lam, ∑ κ' ∈ restrictedLabels hG hi hν SQ k' lam',
          twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω (ϕκ κ) (ψκ κ') x := by
      intro x
      have h := twistedPairingIntegrand_finsetSum hG hi hν D hK hρ hSQ SP Tp ω
        (restrictedLabels hG hi hν SQ k lam) (restrictedLabels hG hi hν SQ k' lam') ϕκ ψκ
        (fun κ _ => (hϕκ κ).2.1.1)
        (fun κ _ S hS => isLeftInvariantUnder_unipotent_of_isAutomorphicOn hG hi hν hS hSQ hsmooth
          Kinf rho (hϕκ κ))
        (fun κ' _ => (hψκ κ').2.1.1)
        (fun κ' _ S hS => isLeftInvariantUnder_unipotent_of_isAutomorphicOn hG hi hν hS hSQ
          hsmooth Kinf rho (hψκ κ')) x
      have e1 : (fun y => ∑ κ ∈ restrictedLabels hG hi hν SQ k lam, ϕκ κ y) = ϕ := by
        funext y
        have h1 := congrFun hϕdec y
        rw [Finset.sum_apply] at h1
        exact h1
      have e2 : (fun y => ∑ κ' ∈ restrictedLabels hG hi hν SQ k' lam', ψκ κ' y) = ψ := by
        funext y
        have h1 := congrFun hψdec y
        rw [Finset.sum_apply] at h1
        exact h1
      rw [e1, e2] at h
      exact h
    simp_rw [hfun]
    refine ⟨integrable_finsetSum _ fun κ hκ => integrable_finsetSum _ fun κ' hκ' =>
      (hC κ κ' ω (hmem κ hκ κ' hκ')).2.1, ?_⟩
    rw [integral_finsetSum _ fun κ hκ => integrable_finsetSum _ fun κ' hκ' =>
      (hC κ κ' ω (hmem κ hκ κ' hκ')).2.1]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [integral_finsetSum _ fun κ' hκ' => (hC κ κ' ω (hmem κ hκ κ' hκ')).2.1]
    refine Finset.sum_congr rfl fun κ' hκ' => ?_
    rw [(hC κ κ' ω (hmem κ hκ κ' hκ')).2.2, NNReal.smul_def, Complex.real_smul, mul_comm]
  · clear hconv
    choose p hp hpe using fun κ κ' => pairTerm_isPolyExpWithin hG hi hν D hK hρ SQ rho hsmooth Kinf
      hSQ SP H11 node Qc Rc hdata.1 (coneTermConstant hG hi hν D hK hρ SQ hSQ) κ κ' (hϕκ κ)
      (hψκ κ') (kκ κ) (kκ' κ') (fun S => (hkκ κ S).trans (hk S))
      (fun S => (hkκ' κ' S).trans (hk' S)) (lamκ κ) (lamκ' κ') (fκ κ) (fκ' κ') (hfκ κ)
      (hfκ' κ') (hctκ κ) (hctκ' κ') (hint κ κ') ω₀
    clear hint H11
    refine ⟨fun Tp => ∑ κ ∈ restrictedLabels hG hi hν SQ k lam,
      ∑ κ' ∈ restrictedLabels hG hi hν SQ k' lam', p κ κ' Tp *
        (((Measure.haarScalarFactor μ₁ (Measure.haar : Measure (normOneSubgroup F G)) : ℝ≥0) :
          ℝ) : ℂ), ?_, fun Tp hTp => ?_⟩
    · have hterm : ∀ κ ∈ restrictedLabels hG hi hν SQ k lam,
          ∀ κ' ∈ restrictedLabels hG hi hν SQ k' lam',
          Langlands.Analysis.IsPolyExpWithin
            {ℓ | ∃ (S : Idx) (_ : S ≤ Q[SQ]) (j : Fin (k S)) (j' : Fin (k' S)),
              ℓ = ω₀.comp (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) -
                  ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν)) +
                truncatedInnerProductExponent F i ν hG hi hν D S (lam S j) (lam' S j')}
            ((Finset.univ : Finset ρ).card * ((Nat.card Idx * (b * b) * (l₁ + 1)) * (n + n + 1)))
            (fun Tp => p κ κ' Tp * (((Measure.haarScalarFactor μ₁
              (Measure.haar : Measure (normOneSubgroup F G)) : ℝ≥0) : ℝ) : ℂ)) := by
        intro κ _ κ' _
        refine (((hp κ κ').const_mul _).congr fun v => mul_comm _ _).mono_exponents ?_
        rintro _ ⟨ℓ, ⟨S, hS, j, j', rfl⟩, rfl⟩
        obtain ⟨j₀, hj₀, hr⟩ := hlabκ κ S hS j
        obtain ⟨j₀', hj₀', hr'⟩ := hlabκ' κ' S hS j'
        refine ⟨S, hS, j₀, j₀', ?_⟩
        rw [hj₀, hj₀']
        exact twistedPairingConeExponent_comp_weightCoordinates_add hG hi hν D hSQ ω₀ hS (lam S j₀)
          (lam' S j₀') hr hr'
      have h1 := Langlands.Analysis.IsPolyExpWithin.finset_sum
        (restrictedLabels hG hi hν SQ k lam)
        (f := fun κ Tp => ∑ κ' ∈ restrictedLabels hG hi hν SQ k' lam', p κ κ' Tp *
          (((Measure.haarScalarFactor μ₁ (Measure.haar : Measure (normOneSubgroup F G)) : ℝ≥0) :
            ℝ) : ℂ))
        fun κ hκ => Langlands.Analysis.IsPolyExpWithin.finset_sum
          (restrictedLabels hG hi hν SQ k' lam') fun κ' hκ' => hterm κ hκ κ' hκ'
      exact h1.mono_bound (Nat.mul_le_mul hcard (Nat.mul_le_mul_right _ hcard'))
    · exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun κ' _ => by
        rw [hpe κ κ' Tp hTp]

open Langlands.Analysis.Meromorphic in
/-- **The `Q`-term for automorphic forms on the level of `P`.** The conclusion of `exists_qTerm`
for automorphic forms `φ`, `ψ` on `P(F) U_P(𝔸) \ G(𝔸)` with constant-term expansions along the
standard `S ⊆ P`: the `Q`-term only involves the constant terms `φ_Q`, `ψ_Q`, which are automorphic
on the level of `Q`. -/
theorem exists_qTerm_of_automorphicOn {SP : Finset Roots} (hQP : SQ ⊆ SP) (hSP : SP ⊆ Δf)
    (hrho : IsClosedSubgroup rho)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure] {c₀ : ℝ}
    (HD : RelativeDecayAt hG hi hν D hK hρ SQ rho hsmooth Kinf c₀) {b n l₁ : ℕ}
    (H11 : LeviElevenAt hG hi hν D hK hρ SQ rho hsmooth Kinf c₀ b n l₁)
    {ρ : Type} [Fintype ρ] {node : ρ → (Δf \ SQ : Finset Roots) → ℝ}
    {Qc : ρ → ((Δf \ SQ : Finset Roots) → ℝ) → ℂ}
    {Rc : ρ → MvPolynomial (Δf \ SQ : Finset Roots) ℂ}
    (hdata : IsTranslatedConeData
      (ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi))
      (volume : Measure ((Δf \ SQ : Finset Roots) → ℝ)) (ArthurRelative.coneRootSet SQ Δf SP)
      (n + n) node Qc Rc)
    (k k' : Idx → ℕ) (hk : ∀ S, k S ≤ b) (hk' : ∀ S, k' S ≤ b)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S))
    {φ ψ : Points → ℂ} (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SP] φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SP] ψ)
    (f : ∀ S : Idx, Fin (k S) → Points → ℂ) (f' : ∀ S : Idx, Fin (k' S) → Points → ℂ)
    (hf : ∀ S, S ≤ Q[SP] → ∀ j, (𝓕).HasPolynomialOrbit S (lam S j) n (f S j))
    (hf' : ∀ S, S ≤ Q[SP] → ∀ j, (𝓕).HasPolynomialOrbit S (lam' S j) n (f' S j))
    (hct : ∀ S, S ≤ Q[SP] → (𝓕).constantTerm S φ = ∑ j, f S j)
    (hct' : ∀ S, S ≤ Q[SP] → (𝓕).constantTerm S ψ = ∑ j, f' S j) :
    ∃ M : (V T →ₗ[ℝ] ℂ) → V T → ℂ,
      (∀ Tp : V T, IsMeromorphicInCoordinatesOn (fun ω => M ω Tp)
        (qRegularSet hG hi hν D SQ hSQ SP k k' lam lam')) ∧
      (∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ negativeCorootParameters ν D C,
          Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)) =>
              twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
                ((q.out : normOneSubgroup F G) : Points))
            (parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) ∧
          ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)),
              twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
                ((q.out : normOneSubgroup F G) : Points)
              ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) = M ω Tp) ∧
      ∀ ω₀ : V T →ₗ[ℝ] ℂ, ∃ p : V T → ℂ,
        Langlands.Analysis.IsPolyExpWithin
          {ℓ | ∃ (S : Idx) (_ : S ≤ Q[SQ]) (j : Fin (k S)) (j' : Fin (k' S)),
            ℓ = ω₀.comp (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) -
                ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν)) +
              truncatedInnerProductExponent F i ν hG hi hν D S (lam S j) (lam' S j')}
          (b * (b * ((Finset.univ : Finset ρ).card *
            ((Nat.card Idx * (b * b) * (l₁ + 1)) * (n + n + 1))))) p ∧
        ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) → M ω₀ Tp = p Tp := by
  have hle : Q[SQ] ≤ Q[SP] := by
    change (SQ : Set Roots) ∩ Δ ⊆ (SP : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hQP)
  have hϕ := constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ hle φ hφ
  have hψ' := constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ hle ψ hψ
  have htrans : ∀ {θ : Points → ℂ}, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SP] θ →
      ∀ S, S ≤ Q[SQ] → (𝓕).constantTerm S ((𝓕).constantTerm Q[SQ] θ) = (𝓕).constantTerm S θ :=
    fun hθ S hS => (𝓕).constantTerm_constantTerm_of_le_of_rationalParabolicInvariant hS hθ.2.1.1
      (fun x hx g => hθ.1 x
        ((𝓕).rationalImage_le_parabolicQuotientSubgroup_of_le (hS.trans hle) hx) g)
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_qTerm hG hi hν D hK hρ SQ rho hsmooth Kinf hSQ hQP hSP μ₁ HD
    H11 hdata k k' hk hk' lam lam' hϕ hψ' f f' (fun S hS => hf S (hS.trans hle))
    (fun S hS => hf' S (hS.trans hle)) (fun S hS => (htrans hφ S hS).trans (hct S (hS.trans hle)))
    (fun S hS => (htrans hψ S hS).trans (hct' S (hS.trans hle))) (hct _ hle) (hct' _ hle)
  refine ⟨M, hM1, fun Tp hTp => ?_, hM3⟩
  obtain ⟨C, hC0, hC⟩ := hM2 Tp hTp
  refine ⟨C, hC0, fun ω hω => ?_⟩
  have h := hC ω hω
  rw [twistedPairingIntegrand_familyConstantTerm hG hi hν D hK hρ hQP hSP Tp ω hφ.2.1.1 hψ.2.1.1
    hφ.1 hψ.1] at h
  exact h

/-- The singular hyperplanes of the `Q`-term: the pairs `(X, z)` with `X = v(u_j) ∈ 𝔞_0` the image
of the vector `u_j = coneEdge j`, the negative of a generating ray of the cone, and
`z = −twistedPairingConeExponent 0 (κ + conj κ' − 2ρ_Q)(u_j)`, for the
restricted labels `κ`, `κ'`; the closed form of the `Q`-term may be singular where `ω(X) = z`. -/
def qHyperplanes (SP : Finset Roots) (k k' : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S)) :
    Finset (V T × ℂ) :=
  ((restrictedLabels hG hi hν SQ k lam ×ˢ restrictedLabels hG hi hν SQ k' lam') ×ˢ
      (Finset.univ : Finset (Δf \ SQ : Finset Roots))).image fun x =>
    (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi)
        (coneEdge hG hi hν D SQ hSQ SP x.2),
      -(twistedPairingConeExponent hG hi hν D SQ 0 (x.1.1 + parameterConj F ((𝓕).P Q[SQ]) x.1.2 -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ])) (coneEdge hG hi hν D SQ hSQ SP x.2)))

theorem qHyperplanes_fst_ne_zero (SP : Finset Roots) (k k' : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S)) {h : V T × ℂ}
    (hh : h ∈ qHyperplanes hG hi hν D SQ hSQ SP k k' lam lam') : h.1 ≠ 0 := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hh
  exact splitCoordinateVector_coneEdge_ne_zero hG hi hν D SQ hSQ SP x.2

/-- A parameter `ω₀` on none of the hyperplanes `qHyperplanes` is regular for the `Q`-term. -/
theorem mem_qRegularSet_of_forall_ne (SP : Finset Roots) (k k' : Idx → ℕ)
    (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
    (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S)) {ω₀ : V T →ₗ[ℝ] ℂ}
    (h : ∀ h ∈ qHyperplanes hG hi hν D SQ hSQ SP k k' lam lam', ω₀ h.1 ≠ h.2) :
    ω₀ ∈ qRegularSet hG hi hν D SQ hSQ SP k k' lam lam' := by
  refine Set.mem_iInter.mpr fun x j hzero => ?_
  have hmem : (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf
        (coe_simpleFinset_subset hG hi) (coneEdge hG hi hν D SQ hSQ SP j),
      -(twistedPairingConeExponent hG hi hν D SQ 0 (x.1.1 + parameterConj F ((𝓕).P Q[SQ]) x.2.1 -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ])) (coneEdge hG hi hν D SQ hSQ SP j))) ∈
      qHyperplanes hG hi hν D SQ hSQ SP k k' lam lam' :=
    Finset.mem_image.mpr ⟨((x.1.1, x.2.1), j), Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨x.1.2, x.2.2⟩, Finset.mem_univ j⟩, rfl⟩
  refine h _ hmem ?_
  rw [twistedPairingConeExponent_eq_evalAt_add] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end Langlands.Global.ArthurTruncation
