import Langlands.Global.AdelicLeviPairingChartEstimates
import Langlands.Global.AdelicSplitOrbitChamberEstimates
import Langlands.Global.AdelicSquareIntegrableConstantTermOrbits
import Langlands.Analysis.FiniteDimensionalInterpolation

/-! # The kernel of the Levi pairing of square-integrable forms near `ω = 0`

Let `R ⊊ Q` be standard parabolic subgroups and `φ`, `ψ ∈ 𝒜²_Q` square-integrable inducing forms.
This module proves that the `R`-term of the twisted Levi integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` converges absolutely for all `ω ∈ 𝔞_{0,ℂ}^*` with
`|Re ⟨ω, α̌_R − (α̌_R)_Q⟩| ≤ ε` for the projected coroots `α̌_R` of the simple roots `α` of `M_Q`
outside `M_R`, for some `ε > 0` (`ArthurTruncation.exists_integrable_leviPairing_of_squareIntegrable`).
In particular it converges for `ω` near `0`.

Lapid 2011, §5.2 (p.320) and §7 (p.324), uses this convergence for square-integrable forms. It
rests on the exponents of the constant terms along `R`: an exponent of the ordinary action of
`A_R` is `λ = μ + ρ_R`, with Lapid's normalized exponent `μ` (§2, (1), p.311), and for
square-integrable forms `Re μ = ∑_{α ∈ Δ_R^Q} c_α α` with all `c_α < 0` (Mœglin–Waldspurger I.4.11,
pp.74–77, as used in the proof of Lemma 6, Lapid 2011, §6, p.322). The module
`Langlands.Global.AdelicLeviTwistedPairingConvergence` proves convergence for arbitrary automorphic
forms when `Re ⟨ω, α^∨⟩` is very negative. See the paired Markdown file for the proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces AdelicSiegelFactors
  Langlands.LinearAlgebra.RationalSpan Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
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
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))
set_option quotPrecheck false in
local notation "low[" SQ "]" => (𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)
set_option quotPrecheck false in
local notation "L[" SQ "," SR "," h "]" =>
  (𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h
set_option quotPrecheck false in
local notation "ML[" SQ "," SR "," h "]" =>
  (low[SQ]).M ((𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h)
set_option quotPrecheck false in
local notation "mL[" SQ "," SR "," h "]" =>
  map F ((low[SQ]).M (L[SQ, SR, h])) M[SQ]
    ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "pp[" SQ "," SR "," h "]" =>
  positivePointMap F ((low[SQ]).M (L[SQ, SR, h])) ((low[SQ]).A (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "B[" SQ "," SR "," h "]" =>
  relativePositiveSubgroup ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "N[" SQ "," SR "," h "]" =>
  AdelicSubgroupPoints.adelicPoints F M[SQ]
    (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h])))
set_option quotPrecheck false in
local notation "bM[" SQ "," SR "," h "," k "]" =>
  positiveMap F ((low[SQ]).M (L[SQ, SR, h])) (low[SQ]).T ((low[SQ]).torus (L[SQ, SR, h])) _ k

set_option quotPrecheck false in
local notation "pc[" SQ "," SR "," h "," α "]" =>
  ((low[SQ]).projectedSimpleCoroot (L[SQ, SR, h]) α).val
set_option quotPrecheck false in
local notation "sQ[" ω "," SQ "," SR "," h "," α "]" =>
  ((LinearMap.comp ω (LinearMap.id - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)))
    ((low[SQ]).projectedSimpleCoroot (L[SQ, SR, h]) α).val).re


set_option maxHeartbeats 1600000 in
/-- **Interpolation of the relative truncation of a square-integrable form along `A_R`.** Let
`R ⊊ Q` (`Δ_0^R = SR ⊊ SQ = Δ_0^Q`) and `φ ∈ 𝒜²_Q`. There are points `a_1, …, a_m` of the positive
split component `A_R` and functions `ℓ_1, …, ℓ_m` on `A_R` with
`Λ^{T,R}φ(a z) = ∑_j Λ^{T,R}φ(a_j z) ℓ_j(a)` for all `a ∈ A_R`, `z ∈ G(𝔸)`, and there are
`D_β < 0` and constants `G(M) ≥ 0` such that
`∑_j |ℓ_j(x_b)| ≤ |x_b^{ρ_R}| (1 + ∑_α |y_α(b)|)^n e^{∑_β D_β t_β(b)} G(M)`
for every point `b` of the relative positive split component of `R ∩ M_Q` with root coordinates
`t_β(b) ≥ −M` and every `x_b ∈ A_R` with the image of `b` in `G(𝔸)`.

Proof: `φ_R = ∑_k f_k` with polynomial orbits and exponents `λ_k = μ_k + ρ_R` whose normalized
parts `Re μ_k` have strictly negative simple-root coefficients
(`StandardParabolicFamily.exists_polynomialOrbits_constantTerm_of_squareIntegrable`); the orbits
`a ↦ Λ^{T,R}φ(a z)` lie in the finite-dimensional space `splitOrbitSpace`
(`relativeTruncation_mem_splitOrbitSpace`), in which point evaluations interpolate
(`Langlands.Analysis.exists_interpolation`); the bound is
`StandardParabolicFamily.exists_sum_norm_le_of_mem_splitOrbitSpace`. -/
theorem exists_interpolation_relativeTruncation_of_squareIntegrable [IsAffine G.X.left]
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (hKmax : IsMaximalCompactSubgroup F G K)
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hne : SR ≠ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T) {φ : Points → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
      ((𝓕).l Q[SQ]) φ) :
    ∃ (m n : ℕ) (pts : Fin m → (𝓕).positiveSplitComponent Q[SR])
      (ℓ : Fin m → (𝓕).positiveSplitComponent Q[SR] → ℂ)
      (Dv : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ) (Gc : ℝ → ℝ),
      (∀ (a : (𝓕).positiveSplitComponent Q[SR]) (z : Points),
        relativeTruncation hG hi D hK hρ SR Tp φ
            (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) a.val * z) =
          ∑ j, relativeTruncation hG hi D hK hρ SR Tp φ
            (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts j).val * z) * ℓ j a) ∧
      (∀ β, Dv β < 0) ∧ (∀ M₀, 0 ≤ Gc M₀) ∧
      ∀ (M₀ : ℝ) (b : B[SQ, SR, hle]) (xb : (𝓕).positiveSplitComponent Q[SR])
        (t : intrinsicSubgroup F T),
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val = map F T.toGrp G i t.val →
        characterLog F T.toGrp t.val = cocharacterFunctional
          ((low[SQ]).relativeSplitVector (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)) →
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
        ∑ j, ‖ℓ j xb‖ ≤ ‖(𝓕).halfModulus Q[SR] xb.val‖ *
          (1 + ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) ^ n *
          Real.exp (∑ β, Dv β * (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) * Gc M₀ := by
  classical
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  have hlt : Q[SR] < Q[SQ] := by
    refine lt_of_le_of_ne hle fun h => hne ?_
    have h1 : ((SR : Set Roots) ∩ Δ) = ((SQ : Set Roots) ∩ Δ) := congrArg Subtype.val h
    rw [Set.inter_eq_left.mpr hSRΔ, Set.inter_eq_left.mpr hSQΔ] at h1
    exact Finset.coe_injective h1
  have hKmin : IsIwasawaCompact ((𝓕).p (𝓕).bot) K := hK
  obtain ⟨k, n, lam, f, dc, hf, hdec, hdc, hnorm⟩ :=
    (𝓕).exists_polynomialOrbits_constantTerm_of_squareIntegrable hKmax hKmin rho hsmooth hrho
      Q[SQ] Q[SR] hlt hφ
  have := (𝓕).finiteDimensional_splitOrbitSpace Q[SR] lam n
  obtain ⟨m, pts, ℓ, hℓ, hint⟩ :=
    Langlands.Analysis.exists_interpolation ((𝓕).splitOrbitSpace Q[SR] lam n)
  obtain ⟨Dv, Gc, hDv, hGc, hΘ⟩ :=
    (𝓕).exists_sum_norm_le_of_mem_splitOrbitSpace hle lam dc hdc hnorm ℓ hℓ
  refine ⟨m, n, pts, ℓ, Dv, Gc, fun a z => ?_, hDv, hGc, hΘ⟩
  exact hint _ (relativeTruncation_mem_splitOrbitSpace hG hi hν D hK hρ hRQ hSQ Tp hφ.1.2.1.1
    hφ.1.1 hf hdec z) a

set_option maxHeartbeats 3200000 in
/-- **The kernel of the Levi pairing on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`, for interpolated split orbits.**
Let `R ⊆ Q` be standard parabolic subgroups, `φ`, `ψ ∈ 𝒜_Q`, `T` a truncation parameter with the
decay hypothesis `hLG` of `exists_lintegral_leviPairingKernel_le`, and suppose that the orbits of
`Λ^{T,R}φ` and `Λ^{T,R}ψ` under `A_R` are interpolated by functions `ℓ_j`, `ℓ'_j` on `A_R` with
the bounds of `exists_interpolation_relativeTruncation_of_squareIntegrable`. For a compact set
`Ω_g ⊆ G(𝔸)` there is `ε > 0` such that for every `ω` with `|Re ⟨ω, α̌_R − (α̌_R)_Q⟩| ≤ ε` for the
projected coroots of the simple roots `α` of `M_Q` outside `M_R`, the integrals over the chosen
fundamental domain of `(R ∩ M_Q)(F)` in `M_Q(𝔸)¹` of
`|Λ^{T,R}φ(m g)| |Λ^{T,R}ψ(m g)| e^{Re ω(H_R(m) − H_Q(m))} |τ_R^Q(H_0(m) − T)|`
are bounded uniformly for `g ∈ Ω_g`.

Proof: the integral is bounded by an integral over the coordinates of a Siegel set of `M_Q`
adapted to `R ∩ M_Q` (`StandardParabolicFamily.exists_parabolicQuotient_lintegral_le`); on the
chart the integrand is bounded by `exists_norm_chart_le_of_interpolation` and
`exists_chart_cutoff_exponent_le`; the modular density of `A_R^Q` cancels the half-moduli of the
interpolating functions (`StandardParabolicFamily.exists_positiveSplitComponent_relativeSplitPoint`),
and the remaining integral over `A_R^Q` is finite by
`StandardParabolicFamily.lintegral_relativePositive_chamber_lt_top`. -/
theorem exists_lintegral_leviPairingKernel_le_of_interpolation [IsAffine G.X.left] {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SR] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ)
    {m₁ n₁ : ℕ} (pts₁ : Fin m₁ → (𝓕).positiveSplitComponent Q[SR])
    (ℓ₁ : Fin m₁ → (𝓕).positiveSplitComponent Q[SR] → ℂ)
    (Dv₁ : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ) (Gc₁ : ℝ → ℝ)
    (hint₁ : ∀ (a : (𝓕).positiveSplitComponent Q[SR]) (z : Points),
      relativeTruncation hG hi D hK hρ SR Tp φ
          (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) a.val * z) =
        ∑ j, relativeTruncation hG hi D hK hρ SR Tp φ
          (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts₁ j).val * z) * ℓ₁ j a)
    (hDv₁ : ∀ β, Dv₁ β < 0)
    (hΘ₁ : ∀ (M₀ : ℝ) (b : B[SQ, SR, hle]) (xb : (𝓕).positiveSplitComponent Q[SR])
        (t : intrinsicSubgroup F T),
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val = map F T.toGrp G i t.val →
        characterLog F T.toGrp t.val = cocharacterFunctional
          ((low[SQ]).relativeSplitVector (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)) →
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
        ∑ j, ‖ℓ₁ j xb‖ ≤ ‖(𝓕).halfModulus Q[SR] xb.val‖ *
          (1 + ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) ^ n₁ *
          Real.exp (∑ β, Dv₁ β * (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) * Gc₁ M₀)
    {m₂ n₂ : ℕ} (pts₂ : Fin m₂ → (𝓕).positiveSplitComponent Q[SR])
    (ℓ₂ : Fin m₂ → (𝓕).positiveSplitComponent Q[SR] → ℂ)
    (Dv₂ : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ) (Gc₂ : ℝ → ℝ)
    (hint₂ : ∀ (a : (𝓕).positiveSplitComponent Q[SR]) (z : Points),
      relativeTruncation hG hi D hK hρ SR Tp ψ
          (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) a.val * z) =
        ∑ j, relativeTruncation hG hi D hK hρ SR Tp ψ
          (map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) (pts₂ j).val * z) * ℓ₂ j a)
    (hDv₂ : ∀ β, Dv₂ β < 0)
    (hΘ₂ : ∀ (M₀ : ℝ) (b : B[SQ, SR, hle]) (xb : (𝓕).positiveSplitComponent Q[SR])
        (t : intrinsicSubgroup F T),
        map F ((𝓕).P Q[SR]) G ((𝓕).p Q[SR]) xb.val = map F T.toGrp G i t.val →
        characterLog F T.toGrp t.val = cocharacterFunctional
          ((low[SQ]).relativeSplitVector (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)) →
        (∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) →
        ∑ j, ‖ℓ₂ j xb‖ ≤ ‖(𝓕).halfModulus Q[SR] xb.val‖ *
          (1 + ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) ^ n₂ *
          Real.exp (∑ β, Dv₂ β * (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β) * Gc₂ M₀)
    (Ωg : Set Points) (hΩg : IsCompact Ωg) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ω : V T →ₗ[ℝ] ℂ, (∀ α, |sQ[ω, SQ, SR, hle, α]| ≤ ε) →
      ∃ Cfin : ℝ≥0∞, Cfin < ∞ ∧
      ∀ g ∈ Ωg, ∫⁻ n in LeftCosetSpace.fundamentalDomain
          (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])))
          (isDiscrete_parabolicRationalNormOneSubgroup _),
        ‖leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
          (map F M[SQ] G ι[SQ] (n : AdelicGroupPoints F M[SQ])) g‖ₑ ∂Measure.haar ≤ Cfin := by
  classical
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  have hφc : Continuous φ := hφ.2.1.1
  have hψc : Continuous ψ := hψ.2.1.1
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : IsAffineHom (ML[SQ, SR, hle]).X.hom :=
    ((low[SQ]).isCompatible (L[SQ, SR, hle])).levi.isConnectedReductive.isAffineHom
  have : Mono (low[SQ]).i.hom.hom.left := (low[SQ]).maximalSplit.isSplitSubtorus.mono
  obtain ⟨K', hK'⟩ := AdelicGroupPoints.parabolicIwasawaStatement F M[SQ]
    (low[SQ]).connectedReductive _ ((low[SQ]).p (low[SQ]).bot)
    ((low[SQ]).isCompatible (low[SQ]).bot).parabolic
  have hK'I : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K' := hK'.isIwasawaCompact
  -- Siegel coordinates of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`
  obtain ⟨Tm, k, hsetupM⟩ := (low[SQ]).exists_leviSiegelAlgebraicSetup (L[SQ, SR, hle])
  obtain ⟨ΩN, t, ΩM, dM, Lc, da, -, hΩM, hLc, hda, -, hGEN⟩ :=
    (low[SQ]).exists_parabolicQuotient_lintegral_le (L[SQ, SR, hle]) hK'I k hsetupM
  -- the constant terms along `R` and the bounds on the chart
  have hφR := constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ hle φ hφ
  have hψR := constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ hle ψ hψ
  have hΛφ := relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRQ hSQ Tp hφc hφ.1
  have hΛψ := relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRQ hSQ Tp hψc hψ.1
  have hdecφ := hLG _ hφR
  have hdecψ := hLG _ hψR
  rw [hΛφ] at hdecφ
  rw [hΛψ] at hdecψ
  have hfuφ := relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hφc hφ.1
  have hfuψ := relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hψc hψ.1
  obtain ⟨r₁, hr₁, hCB₁⟩ := exists_norm_chart_le_of_interpolation hG hi hν hK hρ hSQ hRQ hle
    hK'I k hsetupM hfuφ hdecφ pts₁ ℓ₁ hint₁ Ωg hΩg t ΩM hΩM
  obtain ⟨r₂, hr₂, hCB₂⟩ := exists_norm_chart_le_of_interpolation hG hi hν hK hρ hSQ hRQ hle
    hK'I k hsetupM hfuψ hdecψ pts₂ ℓ₂ hint₂ Ωg hΩg t ΩM hΩM
  obtain ⟨M₀, hM₀, hCB⟩ := exists_chart_cutoff_exponent_le hG hi hν D hK hρ hSQ hRQ hle hK'I k
    hsetupM Tp ΩM hΩM
  have hI : ((L[SQ, SR, hle]).val : Set Roots) = (SR : Set Roots) := by
    change (SR : Set Roots) ∩ Δ = (SR : Set Roots)
    exact Set.inter_eq_left.mpr hSRΔ
  have hSRL : ∀ β, β ∈ SR ↔ β ∈ (L[SQ, SR, hle]).val := fun β => by
    rw [← Finset.mem_coe, ← hI]
    exact Iff.rfl
  obtain ⟨nn, Cn, hCn, hchamber⟩ :=
    (low[SQ]).exists_leviChamber_exp_le (L[SQ, SR, hle]) k hSRL t (r₁ + r₂) dM
  obtain ⟨B₁, hB₁0, hB₁⟩ := hCB₁ nn
  obtain ⟨B₂, hB₂0, hB₂⟩ := hCB₂ 0
  -- the integral over the relative split component
  obtain ⟨ε, hε, hfin⟩ := (low[SQ]).lintegral_relativePositive_chamber_lt_top (L[SQ, SR, hle])
    (fun β => Dv₁ β + Dv₂ β) (fun β => add_neg (hDv₁ β) (hDv₂ β))
  refine ⟨ε, hε, fun ω hω => ?_⟩
  obtain ⟨E, hE⟩ := hCB ω
  -- the points of the positive split component of `R`
  choose xb tb hxb hxt htlog hmem hmod using fun b : B[SQ, SR, hle] =>
    (𝓕).exists_positiveSplitComponent_relativeSplitPoint hle b
  have hC0 : 0 ≤ B₁ * B₂ * Cn := mul_nonneg (mul_nonneg hB₁0 hB₂0) hCn
  let Φ : B[SQ, SR, hle] → ℝ≥0∞ := fun b =>
    ENNReal.ofReal (B₁ * B₂ * Cn *
      ((if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
            ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
          Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
            (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
        else 0) * ((∑ j, ‖ℓ₁ j (xb b)‖) * (∑ j, ‖ℓ₂ j (xb b)‖))))
  have hΦfin : ∫⁻ b, AdelicGroupPoints.ParabolicIwasawaMeasure.relativePositiveDensity
      ((low[SQ]).p (L[SQ, SR, hle])) ((low[SQ]).l (L[SQ, SR, hle]))
      ((low[SQ]).a (L[SQ, SR, hle])) b * Φ b ∂da < ∞ := by
    refine hfin (fun α => sQ[ω, SQ, SR, hle, α]) hω M₀
      (B₁ * B₂ * Cn * Real.exp E * (Gc₁ M₀ * Gc₂ M₀)) (n₁ + n₂) da hda _ (fun b => ?_)
    have hρ0 : 0 ≤ AdelicGroupPoints.ParabolicIwasawaMeasure.inverseModulus
        ((low[SQ]).l (L[SQ, SR, hle])) (pp[SQ, SR, hle] b.val) := norm_nonneg _
    by_cases hb : ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
        ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β
    · rw [Set.indicator_of_mem (show (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b ∈
        {y : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ |
          ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle]) y β} from hb)]
      have hreal := density_mul_chart_le (E := E)
        (S := ∑ α, sQ[ω, SQ, SR, hle, α] *
          (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
        Dv₁ Dv₂ ((low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
          ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b))
        (hmod b) hρ0 hC0 (hΘ₁ M₀ b (xb b) (tb b) (hxt b) (htlog b) hb)
        (hΘ₂ M₀ b (xb b) (tb b) (hxt b) (htlog b) hb)
        (Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
      change ENNReal.ofReal (AdelicGroupPoints.ParabolicIwasawaMeasure.inverseModulus
          ((low[SQ]).l (L[SQ, SR, hle])) (pp[SQ, SR, hle] b.val)) *
        ENNReal.ofReal (B₁ * B₂ * Cn *
          ((if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
                ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
              Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
                (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
            else 0) * ((∑ j, ‖ℓ₁ j (xb b)‖) * (∑ j, ‖ℓ₂ j (xb b)‖)))) ≤ _
      rw [ite_eq_left hb, ← ENNReal.ofReal_mul hρ0]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [Set.indicator_of_notMem (show (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b ∉
        {y : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ |
          ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle]) y β} from hb)]
      change _ * ENNReal.ofReal (B₁ * B₂ * Cn *
          ((if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
                ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
              Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
                (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
            else 0) * ((∑ j, ‖ℓ₁ j (xb b)‖) * (∑ j, ‖ℓ₂ j (xb b)‖)))) ≤ _
      rw [ite_eq_right hb, zero_mul, mul_zero, ENNReal.ofReal_zero, mul_zero]
  refine ⟨Lc * ∫⁻ b, AdelicGroupPoints.ParabolicIwasawaMeasure.relativePositiveDensity
    ((low[SQ]).p (L[SQ, SR, hle]))
    ((low[SQ]).l (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b * Φ b ∂da,
    ENNReal.mul_lt_top hLc hΦfin, fun g hg => ?_⟩
  -- the integrand on `M_Q(𝔸)`
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφ.1).2
  have hψU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hψ.1).2
  have hφP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφ.1).1
  have hψP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hψ.1).1
  let fM : AdelicGroupPoints F M[SQ] → ℝ≥0∞ := fun m =>
    ‖leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ (map F M[SQ] G ι[SQ] m) g‖ₑ
  have hfm : Measurable fM :=
    ((measurable_leviPairingKernel hG hi hν D hK hρ hRQ hSQ Tp ω hφc.measurable hψc.measurable
      hφU hψU).comp ((map F M[SQ] G ι[SQ]).continuous.measurable.prodMk measurable_const)).enorm
  have hfinv : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])),
      ∀ m : AdelicGroupPoints F M[SQ], fM (g₀ * m) = fM m := by
    intro g₀ hg₀ m
    simp only [fM]
    rw [map_mul, leviPairingKernel_rational_mul hG hi hν D hK hρ hRQ hSQ Tp ω hφP hψP
      (map_intrinsicParabolic_mem_rationalImage_standard hG hi hν hSQ hRQ hle hg₀)]
  have h1 := hGEN fM hfm hfinv Φ (by
    intro n _ b x hx y hy κ hκ
    have hA := hB₁ g hg n b x hx y hy κ hκ (xb b) (hxb b)
    have hB := hB₂ g hg n b x hx y hy κ hκ (xb b) (hxb b)
    have hX := hE n b x y hy κ hκ _ rfl
    have hX0 : 0 ≤ Real.exp (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
          (height hi hK hρ (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
            (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
              mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ))) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (height hi hK hρ (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
            (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
              mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ))))).re *
        ‖((ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
          (height hi hK hρ (map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
            (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
              mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ)) - Tp) : ℤ) : ℂ)‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hreal := chart_product_le_of_interpolation hA hB hX (hchamber x hx) (norm_nonneg _) hX0
      hB₁0 hB₂0 (Finset.sum_nonneg fun j _ => norm_nonneg _)
      (Finset.sum_nonneg fun j _ => norm_nonneg _)
    have h0 : 0 ≤ B₁ * B₂ * Cn *
        ((if ∀ β, -M₀ ≤ (low[SQ]).relativeSplitRootCoordinates (L[SQ, SR, hle])
              ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) β then
            Real.exp E * Real.exp (∑ α, sQ[ω, SQ, SR, hle, α] *
              (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α)
          else 0) * ((∑ j, ‖ℓ₁ j (xb b)‖) * (∑ j, ‖ℓ₂ j (xb b)‖))) := by
      refine mul_nonneg hC0 (mul_nonneg ?_ (mul_nonneg
        (Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)))
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      · exact le_rfl
    simp only [fM, Φ]
    rw [← ofReal_norm, norm_leviPairingKernel, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 NNReal.zero_le_coe), mul_assoc
        (‖relativeTruncation hG hi D hK hρ SR Tp φ _‖ * ‖relativeTruncation hG hi D hK hρ SR Tp ψ _‖)]
    exact ENNReal.ofReal_le_ofReal hreal)
  have h2 : ∫⁻ n in LeftCosetSpace.fundamentalDomain
        (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])))
        (isDiscrete_parabolicRationalNormOneSubgroup _),
      fM (n : AdelicGroupPoints F M[SQ]) ∂Measure.haar =
      ∫⁻ q : LeftCosetSpace (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle]))),
        fM ((q.out : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ])
        ∂LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _) :=
    (LeftCosetSpace.lintegral_discreteQuotientMeasure _ _ Measure.haar
      (f := fun n : normOneSubgroup F M[SQ] => fM (n : AdelicGroupPoints F M[SQ]))
      (hfm.comp measurable_subtype_coe) (fun c₁ hc₁ w => by
        have hc₂ : (c₁ : AdelicGroupPoints F M[SQ]) ∈
            rationalImage F ((low[SQ]).p (L[SQ, SR, hle])) := by
          obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hc₁
          exact ⟨q, rfl⟩
        exact hfinv _ hc₂ _)).symm
  exact h2.trans_le h1

/-! ### The Levi pairing in the coordinates `M_Q(𝔸) = A_Q × M_Q(𝔸)¹` -/

set_option maxHeartbeats 1600000 in
/-- **Absolute convergence near `ω = 0` of the `R`-term of the Levi integral of square-integrable
forms, in the coordinates of the canonical family.** Let `R ⊊ Q` be standard parabolic subgroups
(`Δ_0^R = SR ⊊ SQ = Δ_0^Q`), `φ`, `ψ ∈ 𝒜²_Q`, `T` a truncation parameter with the decay
hypothesis `hLG`, `β` a continuous compactly supported weight and `λ` a parameter. Let `Γ` be a
subgroup of `M_Q(F)` whose image in `G(𝔸)` lies in `R(F)` and which contains the rational points
of the parabolic subgroup `R ∩ M_Q` of `M_Q`. Then there is `ε > 0` such that for every `ω` with
`|Re ⟨ω, α̌_R − (α̌_R)_Q⟩| ≤ ε` for the projected coroots of the simple roots `α` of `M_Q` outside
`M_R`, the function
`(k, m) ↦ β(y(m)) m^λ Λ^{T,R}φ(m k) conj(Λ^{T,R}ψ(m k)) e^{ω(H_R(m) − H_Q(m))} τ_R^Q(H_0(m) − T)`
is integrable on `K × Γ \ M_Q(𝔸)` for the quotient of any Haar measure `μ_M` on `M_Q(𝔸)`.

The proof is that of `exists_integrable_leviPairing_family`, with the kernel bound
`exists_lintegral_leviPairingKernel_le_of_interpolation`. -/
theorem exists_integrable_leviPairing_family_of_squareIntegrable [IsAffine G.X.left] {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (hKmax : IsMaximalCompactSubgroup F G K)
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hne : SR ≠ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ,
      (𝓕).IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q[SR] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
      ((𝓕).l Q[SQ]) φ)
    (hψ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
      ((𝓕).l Q[SQ]) ψ)
    (Γ : Subgroup (AdelicGroupPoints F M[SQ]))
    (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M[SQ])))
    (hΓ₁ : Γ ≤ rationalSubgroup F M[SQ])
    (hΓ₂ : ∀ g₀ ∈ Γ, map F M[SQ] G ι[SQ] g₀ ∈
      rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)))
    (hΓ₃ : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])), g₀ ∈ Γ)
    (μM : Measure (AdelicGroupPoints F M[SQ])) (hμM : μM.IsHaarMeasure) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P Q[SQ])) {β : (Fin n → ℝ) → ℝ}
    (hβc : Continuous β) (hβs : HasCompactSupport β)
    (lam : ComplexCharacterParameter F ((𝓕).P Q[SQ])) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ω : V T →ₗ[ℝ] ℂ, (∀ α, |sQ[ω, SQ, SR, hle, α]| ≤ ε) →
      Integrable (fun z : K × LeftCosetSpace Γ =>
        (β (parameterCoordinates F ((𝓕).P Q[SQ]) e (characterLog F ((𝓕).P Q[SQ])
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out))) : ℂ) *
          parameterPower F ((𝓕).P Q[SQ]) lam
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out) *
          leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
            (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ])
              (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out)) (z.1 : Points))
        ((compactHaarProbability F G K hK.isCompact).prod
          (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) := by
  classical
  have := hμM
  have hφA : (𝓕).IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q[SQ] φ :=
    hφ.1
  have hψA : (𝓕).IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q[SQ] ψ :=
    hψ.1
  have hφc : Continuous φ := hφA.2.1.1
  have hψc : Continuous ψ := hψA.2.1.1
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have ha : IsSplitComponent ((𝓕).a Q[SQ]) := ((𝓕).isCompatible Q[SQ]).splitComponent
  have hM : IsConnectedReductive M[SQ] := ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive
  obtain ⟨π', hπ'⟩ := (𝓕).exists_leviRetraction Q[SQ]
  -- the compact set of second variables of the kernel
  have hΩ := InducedInnerProductIntegrable.isCompact_image_tsupport_positiveCoordinates_mul
    (p := (𝓕).p Q[SQ]) e hM ha ha.1.1.1 hπ' hβs hK.isCompact
  -- the interpolation of the relative truncations
  obtain ⟨m₁, n₁, pts₁, ℓ₁, Dv₁, Gc₁, hint₁, hDv₁, -, hΘ₁⟩ :=
    exists_interpolation_relativeTruncation_of_squareIntegrable hG hi hν D hK hρ rho hsmooth hrho
      hKmax hSQ hRQ hne hle Tp hφ
  obtain ⟨m₂, n₂, pts₂, ℓ₂, Dv₂, Gc₂, hint₂, hDv₂, -, hΘ₂⟩ :=
    exists_interpolation_relativeTruncation_of_squareIntegrable hG hi hν D hK hρ rho hsmooth hrho
      hKmax hSQ hRQ hne hle Tp hψ
  obtain ⟨ε, hε, hfinC⟩ := exists_lintegral_leviPairingKernel_le_of_interpolation hG hi hν D hK hρ
    rho hsmooth hrho _ hSQ hRQ hle Tp hLG hφA hψA pts₁ ℓ₁ Dv₁ Gc₁ hint₁ hDv₁ hΘ₁
    pts₂ ℓ₂ Dv₂ Gc₂ hint₂ hDv₂ hΘ₂ _ hΩ
  refine ⟨ε, hε, fun ω hω => ?_⟩
  obtain ⟨Cfin, hCfin, hint⟩ := hfinC ω hω
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφA.1).2
  have hψU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hψA.1).2
  have hφP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφA.1).1
  have hψP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hψA.1).1
  have hle' : ∀ g₀ ∈ parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])),
      ((g₀ : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ]) ∈ Γ := by
    intro g₀ hg₀
    refine hΓ₃ _ ?_
    obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hg₀
    exact ⟨q, rfl⟩
  exact InducedInnerProductIntegrable.integrable_weightedKernel e hM ha ha.1.1.1 hπ' hK.isCompact
    μM hβc hβs lam Γ hΓ hΓ₁ _ (isDiscrete_parabolicRationalNormOneSubgroup _) hle'
    (measurable_leviPairingKernel hG hi hν D hK hρ hRQ hSQ Tp ω hφc.measurable hψc.measurable
      hφU hψU)
    (fun g₀ hg₀ m g => by
      rw [map_mul]
      exact leviPairingKernel_rational_mul hG hi hν D hK hρ hRQ hSQ Tp ω hφP hψP (hΓ₂ g₀ hg₀) _ g)
    (fun b m g => leviPairingKernel_positivePointMap_mul hG hi hν D hK hρ hSQ hRQ Tp ω φ ψ b m g)
    Cfin hCfin
    (fun b hb k => hint _ (Set.mul_mem_mul ⟨b, subset_tsupport _ hb, rfl⟩ k.2))

/-! ### Convergence -/

set_option maxHeartbeats 1600000 in
/-- **Absolute convergence near `ω = 0` of the `R`-term, `R ⊊ Q`, of the Levi integral of
square-integrable forms.** Let `R ⊊ Q` be standard parabolic subgroups
(`Δ_0^R = SR ⊊ SQ = Δ_0^Q`), `φ`, `ψ ∈ 𝒜²_Q`, `T` a truncation parameter with the decay
hypothesis `hLG`, `β` a continuous compactly supported weight and `λ` a parameter. Then there
are `ε > 0` and a finite set `S_v ⊆ 𝔞_0` such that for every `ω` with `|Re ⟨ω, v⟩| ≤ ε` for all
`v ∈ S_v`, the function
`(k, m) ↦ β(y(m)) m^λ Λ^{T,R}φ(m k) conj(Λ^{T,R}ψ(m k)) e^{ω(H_R(m) − H_Q(m))} τ_R^Q(H_0(m) − T)`
is integrable on `K × (R ∩ M_Q)(F) \ M_Q(𝔸)` for the quotient of any Haar measure on `M_Q(𝔸)`.
The set `S_v` consists of the vectors `α̌_R − (α̌_R)_Q` for the projected coroots `α̌_R` of the
simple roots `α` of `M_Q` outside `M_R`.

The Levi component and the parabolic subgroup are the standard ones of a set `J` of characters
equal to the index set of `Q` in the canonical family, so that the statement applies to `J = SQ`;
the proof replaces `J` by that index set and applies
`exists_integrable_leviPairing_family_of_squareIntegrable` to `Γ = (R ∩ M_Q)(F)`. -/
theorem exists_integrable_leviPairing_of_squareIntegrable [IsAffine G.X.left] {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (hKmax : IsMaximalCompactSubgroup F G K)
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hne : SR ≠ SQ)
    (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ,
      (𝓕).IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho Q[SR] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (J : Set Roots) (hJ : J = (Q[SQ]).val)
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) (Standard.parabolicHom i ν J)
      (Standard.unipotentToParabolic i ν J) (Standard.leviToParabolic i ν J) φ)
    (hψ : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) (Standard.parabolicHom i ν J)
      (Standard.unipotentToParabolic i ν J) (Standard.leviToParabolic i ν J) ψ)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν J))) [μM.IsHaarMeasure] {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Sv : Finset (V T), ∀ ω : V T →ₗ[ℝ] ℂ, (∀ v ∈ Sv, |(ω v).re| ≤ ε) →
      Integrable (fun z : K × LeftCosetSpace
          (leviParabolicRationalSubgroup i ν (SR : Set Roots) J) =>
        (β (parameterCoordinates F _ e (characterLog F _
            (map F _ _ (Standard.leviToParabolic i ν J) z.2.out))) : ℂ) *
          parameterPower F _ lam (map F _ _ (Standard.leviToParabolic i ν J) z.2.out) *
          leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
            (map F _ G (Standard.parabolicHom i ν J)
              (map F _ _ (Standard.leviToParabolic i ν J) z.2.out)) (z.1 : Points))
        ((compactHaarProbability F G K hK.isCompact).prod
          (leviParabolicQuotientMeasure i ν (SR : Set Roots) J μM)) := by
  classical
  subst hJ
  have hle : Q[SR] ≤ Q[SQ] := by
    change (SR : Set Roots) ∩ Δ ⊆ (SQ : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  have hΓ₂ : ∀ g₀ ∈ leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val,
      map F M[SQ] G ι[SQ] g₀ ∈
        rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) := by
    intro g₀ hg₀
    obtain ⟨w, hw, hwa⟩ :=
      Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp hg₀).2)
    have h := (mem_parabolicRationalSubgroup_iff w).mp hw
    have hwa' : (w : Points) = map F M[SQ] G ι[SQ] g₀ := hwa
    rw [← hwa']
    exact h
  have hΓ₃ : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])),
      g₀ ∈ leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val := by
    intro g₀ hg₀
    have hR := map_intrinsicParabolic_mem_rationalImage_standard hG hi hν hSQ hRQ hle hg₀
    refine Subgroup.mem_inf.mpr ⟨rationalImage_le_rationalSubgroup _ hg₀,
      Subgroup.mem_comap.mpr ?_⟩
    exact Subgroup.mem_map.mpr ⟨⟨_, rationalImage_le_rationalSubgroup _ hR⟩,
      (mem_parabolicRationalSubgroup_iff _).mpr hR, rfl⟩
  obtain ⟨ε, hε, hint⟩ := exists_integrable_leviPairing_family_of_squareIntegrable hG hi hν D hK hρ
    rho hsmooth hrho hKmax hSQ hRQ hne hle Tp hLG hφ hψ
    (leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val)
    (isDiscrete_leviParabolicRationalSubgroup i ν _ _) inf_le_left hΓ₂ hΓ₃ μM ‹μM.IsHaarMeasure› e
    hβc hβs lam
  refine ⟨ε, hε, Finset.univ.image fun α : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) =>
    (LinearMap.id - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) :
      V T →ₗ[ℝ] V T) pc[SQ, SR, hle, α], fun ω hω => hint ω fun α => ?_⟩
  exact hω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

set_option maxHeartbeats 1600000 in
/-- **The `Q`-term of the Levi integral does not depend on `ω`.** Let `φ`, `ψ ∈ 𝒜_Q` and `T` a
truncation parameter with the decay hypothesis `hLG` for `R = Q`. For every `ω ∈ 𝔞_{0,ℂ}^*` the
function
`(k, m) ↦ β(y(m)) m^λ Λ^{T,Q}φ(m k) conj(Λ^{T,Q}ψ(m k)) e^{ω(H_Q(m) − H_Q(m))} τ_Q^Q(H_0(m) − T)`
is integrable on `K × M_Q(F) \ M_Q(𝔸)`: the exponential factor is `1`, and for `ω` with
`Re ⟨ω, α^∨⟩` sufficiently negative the function is integrable by
`exists_integrable_leviPairing_of_eq`. -/
theorem integrable_leviPairing_self_of_eq [IsAffine G.X.left] {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    {SQ : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SQ, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SQ Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (J : Set Roots) (hJ : J = (Q[SQ]).val)
    (hφ : IsAutomorphicFunctionOn F G hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth)
      (parabolicQuotientSubgroup F (Standard.parabolicHom i ν J)
        (Standard.unipotentToParabolic i ν J) (Standard.leviToParabolic i ν J)) Kinf rho φ)
    (hψ : IsAutomorphicFunctionOn F G hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth)
      (parabolicQuotientSubgroup F (Standard.parabolicHom i ν J)
        (Standard.unipotentToParabolic i ν J) (Standard.leviToParabolic i ν J)) Kinf rho ψ)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν J))) [μM.IsHaarMeasure] {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ) :
    Integrable (fun z : K × LeftCosetSpace
        (leviParabolicRationalSubgroup i ν (SQ : Set Roots) J) =>
      (β (parameterCoordinates F _ e (characterLog F _
          (map F _ _ (Standard.leviToParabolic i ν J) z.2.out))) : ℂ) *
        parameterPower F _ lam (map F _ _ (Standard.leviToParabolic i ν J) z.2.out) *
        leviPairingKernel hG hi D hK hρ SQ SQ Tp ω φ ψ
          (map F _ G (Standard.parabolicHom i ν J)
            (map F _ _ (Standard.leviToParabolic i ν J) z.2.out)) (z.1 : Points))
      ((compactHaarProbability F G K hK.isCompact).prod
        (leviParabolicQuotientMeasure i ν (SQ : Set Roots) J μM)) := by
  obtain ⟨C, -, hC⟩ := exists_integrable_leviPairing_of_eq hG hi hν D hK hρ rho hsmooth hrho Kinf
    hSQ (Finset.Subset.refl SQ) Tp hLG (φ := φ) (ψ := ψ) (by subst hJ; exact hφ)
    (by subst hJ; exact hψ) J hJ μM e hβc hβs lam
  obtain ⟨ω', hω'⟩ := negativeCorootParameters_nonempty hG hi hν D C
  refine (hC ω' hω').congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [leviPairingKernel, sub_self, map_zero]

end Langlands.Global.ArthurTruncation
