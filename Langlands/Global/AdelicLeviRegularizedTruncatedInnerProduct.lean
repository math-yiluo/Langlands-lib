import Langlands.Global.AdelicTruncatedEisensteinAsymptoticsStatement

/-! # The regularized inner product of truncated automorphic forms on a Levi subgroup

Lapid 2011, §5.2 (p.320) and §7 (p.324), after Jacquet–Lapid–Rogawski 1999, for the Levi
component `M_Q` of a standard parabolic subgroup `Q`. For functions `φ`, `ψ` on `G(𝔸)`, a
truncation parameter `T ∈ 𝔞_0` and `ω ∈ 𝔞_{0,ℂ}^*`, Lapid's integral `I^{M_Q}` of the restrictions
`m ↦ φ(m k)`, `m ↦ ψ(m k)` to `M_Q(𝔸)`, integrated over `k ∈ K`, is

`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk = ∑_{R ⊆ Q} ∫_K ∫_{(R ∩ M_Q)(F) \ M_Q(𝔸)¹}
  Λ^{T,R}φ(m k) · conj(Λ^{T,R}ψ(m k)) · e^{⟨ω, H_R(m)⟩} τ_R^Q(H_R(m) − T) dm dk`.

As in the inner product `(·,·)_Q` of the Library (`inducedInnerProduct`), the integral over
`M_Q(𝔸)¹` is written as an integral over `M_Q(𝔸)` against a weight `β(y(m))` of the coordinates
`y(m)` of `H_Q(m) ∈ 𝔞_Q`. The integrand is `β(y(m)) · F(m, k)`, where `F(m, k)` is the product
of `m^{-(x + x̄')}`, the two relative truncations, the twist `e^{ω(H_R(m) − H_Q(m))}` and the
cutoff `τ_R^Q`. When `φ`, `ψ` are left `U_Q(𝔸)`-invariant with `A_Q`-central exponents `x`, `x'`,
the factor `F` is invariant under the split component `A_Q`; the weight `β(y(m))` is not. For a
Haar measure `μ_M`, write `m = a m₁` with `a ∈ A_Q` and `m₁ ∈ M_Q(𝔸)¹`, the Haar measure on
`A_Q` being the Lebesgue measure `dy` of the coordinates `y(a)`. The integral over `y` then
supplies the factor `∫ β`, and for `∫ β = 1` what remains is the integral of `F` over
`M_Q(𝔸)¹` for the measure `μ_M / dy`, Lapid's norm-one integral.

* `leviParabolicRationalSubgroup`: the rational points `(R ∩ M_Q)(F)` inside `M_Q(𝔸)`.
* `leviParabolicQuotientMeasure`: the quotient measure on `(R ∩ M_Q)(F) \ M_Q(𝔸)`.
* `leviTwistedPairingIntegrand`: the integrand of the `R`-term.
* `leviTwistedTruncatedInnerProduct`: the sum of the iterated integrals.
* `IsLeviTwistedTruncatedInnerProductConvergent`: all integrands are integrable.
* `HasRegularizedLeviTruncatedInnerProduct`: a value of the meromorphic continuation.
* `regularizedLeviTruncatedInnerProduct`: the regularized value. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}

section Quotients

variable (i ν)

/-- The rational points `(R ∩ M_Q)(F)` of the standard parabolic subgroup `R ∩ M_Q` of the Levi
component `M_Q` of the standard parabolic `Q` with `Δ_0^Q = JQ`, where `Δ_0^R = JR`: the rational
points of `M_Q` whose image in `G(𝔸)` lies in the image of `R(F)`. -/
def leviParabolicRationalSubgroup (JR JQ : Set (characterLattice T)) :
    Subgroup (AdelicGroupPoints F (Standard.leviScheme i ν JQ)) :=
  rationalSubgroup F (Standard.leviScheme i ν JQ) ⊓
    (parabolicRationalImage (Standard.parabolicHom i ν JR)).comap
      (map F (Standard.leviScheme i ν JQ) G
        (Standard.leviToParabolic i ν JQ ≫ Standard.parabolicHom i ν JQ)).toMonoidHom

omit [Mono i.hom.hom.left] in
theorem isDiscrete_leviParabolicRationalSubgroup (JR JQ : Set (characterLattice T)) :
    IsDiscrete (leviParabolicRationalSubgroup i ν JR JQ :
      Set (AdelicGroupPoints F (Standard.leviScheme i ν JQ))) :=
  IsDiscrete.mono (isDiscrete_rationalSubgroup F (Standard.leviScheme i ν JQ)) inf_le_left

/-- The quotient measure on `(R ∩ M_Q)(F) \ M_Q(𝔸)` induced by a measure `μ_M` on `M_Q(𝔸)`
(restriction of `μ_M` to the fundamental domain of `LeftCosetFundamentalDomain`). -/
def leviParabolicQuotientMeasure (JR JQ : Set (characterLattice T))
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν JQ))) :
    Measure (LeftCosetSpace (leviParabolicRationalSubgroup i ν JR JQ)) :=
  LeftCosetSpace.discreteQuotientMeasure (leviParabolicRationalSubgroup i ν JR JQ)
    (isDiscrete_leviParabolicRationalSubgroup i ν JR JQ) μM

end Quotients

section Integrals

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

/-- The integrand of the `R`-term of `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`, for the standard
parabolic subgroups `R ⊆ Q` with `Δ_0^R = SR`, `Δ_0^Q = SQ`, at `k ∈ K` and `m ∈ M_Q(𝔸)`, with
`g = m` read in `G(𝔸)`:
`β(y(m)) · m^{-(x + x̄')} · Λ^{T,R}φ(g k) · conj(Λ^{T,R}ψ(g k)) · e^{ω(H_R(g) − H_Q(g))} ·
τ_R^Q(H_0(g) − T)`.
Here `y(m)` are the coordinates (`parameterCoordinates`) dual to the basis `e` of
`X^*(Q) ⊗ ℝ` of `H_Q(m) ∈ 𝔞_Q` (`characterLog`), `m^λ = parameterPower`, `x̄' = parameterConj x'`,
`Λ^{T,R} = relativeTruncation`, and `H_R(g) ∈ 𝔞_R ⊆ 𝔞_0` is the projection
(`ArthurRelative.levelProjection`) of the height `H_0(g)`. -/
def leviTwistedPairingIntegrand (SR SQ : Finset (characterLattice T)) (Tp : V T) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (β : (Fin n → ℝ) → ℝ)
    (x x' : ComplexCharacterParameter F
      (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (ω : V T →ₗ[ℝ] ℂ) (φ ψ : AdelicGroupPoints F G → ℂ) (k : K)
    (m : AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set (characterLattice T)))) : ℂ :=
  (β (parameterCoordinates F _ e (characterLog F _
      (map F _ _ (Standard.leviToParabolic i ν (SQ : Set (characterLattice T))) m))) : ℂ) *
    parameterPower F _ (-(x + parameterConj F _ x'))
      (map F _ _ (Standard.leviToParabolic i ν (SQ : Set (characterLattice T))) m) *
    relativeTruncation hG hi D hK hρ SR Tp φ
      (map F _ G (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))
        (map F _ _ (Standard.leviToParabolic i ν (SQ : Set (characterLattice T))) m) *
          (k : AdelicGroupPoints F G)) *
    (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SR Tp ψ
      (map F _ G (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))
        (map F _ _ (Standard.leviToParabolic i ν (SQ : Set (characterLattice T))) m) *
          (k : AdelicGroupPoints F G))) *
    Complex.exp (ω
      (ArthurRelative.levelProjection hG hi ν D (SR : Set (characterLattice T))
          (height hi hK hρ (map F _ G (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set (characterLattice T))) m))) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set (characterLattice T))
          (height hi hK hρ (map F _ G (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set (characterLattice T))) m))))) *
    (ArthurRelative.tau hG hi ν D (SR : Set (characterLattice T)) (SQ : Set (characterLattice T))
      (height hi hK hρ (map F _ G (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))
        (map F _ _ (Standard.leviToParabolic i ν (SQ : Set (characterLattice T))) m)) - Tp) : ℂ)

/-- `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` for the standard parabolic subgroup `Q` with
`Δ_0^Q = SQ`, in the weighted form: the sum over `R ⊆ Q` of the iterated integrals of
`leviTwistedPairingIntegrand` over `K` (Haar probability) and `(R ∩ M_Q)(F) \ M_Q(𝔸)` (quotient
measure of `μ_M`); each integral is `0` if its integrand is not integrable. -/
def leviTwistedTruncatedInnerProduct
    (SQ : Finset (characterLattice T))
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set (characterLattice T)))))
    (Tp : V T) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (β : (Fin n → ℝ) → ℝ)
    (x x' : ComplexCharacterParameter F
      (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (φ ψ : AdelicGroupPoints F G → ℂ) (ω : V T →ₗ[ℝ] ℂ) : ℂ :=
  ∑ SR ∈ SQ.powerset,
    ∫ k : K, ∫ q, leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω φ ψ k q.out
        ∂(leviParabolicQuotientMeasure i ν (SR : Set (characterLattice T))
          (SQ : Set (characterLattice T)) μM)
      ∂(compactHaarProbability F G K hK.isCompact)

/-- The integrands defining `leviTwistedTruncatedInnerProduct` are all integrable at `ω` on
`K × (R ∩ M_Q)(F) \ M_Q(𝔸)` for the product of the Haar probability on `K` and the quotient
measure of `μ_M`. -/
def IsLeviTwistedTruncatedInnerProductConvergent
    (SQ : Finset (characterLattice T))
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set (characterLattice T)))))
    (Tp : V T) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (β : (Fin n → ℝ) → ℝ)
    (x x' : ComplexCharacterParameter F
      (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (φ ψ : AdelicGroupPoints F G → ℂ) (ω : V T →ₗ[ℝ] ℂ) : Prop :=
  ∀ SR ∈ SQ.powerset,
    Integrable (fun z : K × LeftCosetSpace (leviParabolicRationalSubgroup i ν
        (SR : Set (characterLattice T)) (SQ : Set (characterLattice T))) =>
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω φ ψ z.1 z.2.out)
      ((compactHaarProbability F G K hK.isCompact).prod
        (leviParabolicQuotientMeasure i ν (SR : Set (characterLattice T))
          (SQ : Set (characterLattice T)) μM))

/-- `v` is the value at `ω₀ ∈ 𝔞_{0,ℂ}^*` of the meromorphic continuation of
`ω ↦ ∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`: some function `I`, meromorphic in linear coordinates
with a domain of holomorphy `U` containing `ω₀`, agrees with the absolutely convergent integral
`leviTwistedTruncatedInnerProduct` on a nonempty set `W` open in linear coordinates, and
`I ω₀ = v`. -/
def HasRegularizedLeviTruncatedInnerProduct
    (SQ : Finset (characterLattice T))
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set (characterLattice T)))))
    (Tp : V T) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (β : (Fin n → ℝ) → ℝ)
    (x x' : ComplexCharacterParameter F
      (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (φ ψ : AdelicGroupPoints F G → ℂ) (ω₀ : V T →ₗ[ℝ] ℂ) (v : ℂ) : Prop :=
  ∃ (I : (V T →ₗ[ℝ] ℂ) → ℂ) (U W : Set (V T →ₗ[ℝ] ℂ)),
    Langlands.Analysis.Meromorphic.IsMeromorphicInCoordinatesOn I U ∧ ω₀ ∈ U ∧ I ω₀ = v ∧
    (∀ (N : ℕ) (c : (Fin N → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (c ⁻¹' W)) ∧ W.Nonempty ∧
    ∀ ω ∈ W,
      IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω ∧
      I ω = leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω

/-- **The regularized Levi integral `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω₀) dk`** (Lapid 2011, §5.2 and
p.324, after Jacquet–Lapid–Rogawski 1999): the value at `ω₀` of the meromorphic continuation of
`leviTwistedTruncatedInnerProduct`, when a continuation holomorphic at `ω₀` exists
(`HasRegularizedLeviTruncatedInnerProduct`), and `0` otherwise. -/
def regularizedLeviTruncatedInnerProduct
    (SQ : Finset (characterLattice T))
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set (characterLattice T)))))
    (Tp : V T) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (β : (Fin n → ℝ) → ℝ)
    (x x' : ComplexCharacterParameter F
      (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
    (φ ψ : AdelicGroupPoints F G → ℂ) (ω₀ : V T →ₗ[ℝ] ℂ) : ℂ :=
  if h : ∃ v, HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω₀ v
  then h.choose
  else 0

end Integrals

end Langlands.Global.ArthurTruncation
