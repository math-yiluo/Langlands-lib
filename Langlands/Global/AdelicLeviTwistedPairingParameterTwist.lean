import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasic
import Langlands.Global.ArthurSiegelPartitionProof
import Langlands.Global.ArthurTruncationRadicalInvariance
import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.Global.AdelicInducedInnerProductIntegrable

/-! # Parameter twists in the Levi integral

For the standard parabolic subgroup `Q` with `Δ_0^Q = SQ` and a compact `K` with
`Q(𝔸)K = G(𝔸)`, the twist `φ_λ(g) = φ(g) e^{⟨λ, H_Q(g)⟩}` (`IsIwasawaCompact.parameterTwist`) of
a function `φ` on `G(𝔸)` by `λ ∈ X^*(Q) ⊗ ℂ` commutes with the relative truncation operators
`Λ^{T,R}` for `R ⊆ Q`:

`Λ^{T,R}(φ_λ)(g) = Λ^{T,R}φ(g) · e^{⟨λ, H_Q(g)⟩}`,

since `H_Q` is invariant under the unipotent radicals of the standard parabolic subgroups and
under `R(F) ⊆ Q(F)`. In the integrand of the Levi integral (`leviTwistedPairingIntegrand`) the
factors `e^{⟨λ, H_Q(m)⟩}` and `conj e^{⟨λ', H_Q(m)⟩} = e^{⟨λ̄', H_Q(m)⟩}` then cancel against
the factor `m^{-(x + x̄')}` when the exponents `x`, `x'` are shifted by `λ`, `λ'`:

`leviTwistedPairingIntegrand … (λ + x₀) (λ' + x₀') ω φ_λ ψ_{λ'} = leviTwistedPairingIntegrand … x₀ x₀' ω φ ψ`

(`leviTwistedPairingIntegrand_parameterTwist`). Consequently the Levi integrals, their
convergence and their regularized values for `(λ + x₀, λ' + x₀', φ_λ, ψ_{λ'})` are those for
`(x₀, x₀', φ, ψ)` (`hasRegularizedLeviTruncatedInnerProduct_parameterTwist_iff`). This compares
the twisted and untwisted forms of the Library integral: the twisted forms of
`LeviRegularizedTruncatedInnerProductSquareIntegrableStatement` reduce to the untwisted forms with
exponents `x₀ = x₀' = ρ_Q`. Lapid (2011, §5.2, p.320) defines the norm-one Levi integral and its
square-integrable specialization. -/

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
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G

section Heights

variable {SQ : Set (characterLattice T)} (hSQ : SQ ⊆ simpleRelativeRoots i ν)
  (hKQ : IsIwasawaCompact (Standard.parabolicHom i ν SQ) K)

include hG hν hSQ in
/-- `e^{⟨λ, H_Q(g)⟩}` through the height `H_0(g) ∈ 𝔞_0` of the minimal parabolic. -/
theorem heightPower_eq_toCharacterDual (lam : ComplexCharacterParameter F
      (Standard.parabolicScheme i ν SQ)) (g : Points) :
    hKQ.heightPower lam g =
      Complex.exp (complexParameterPairing F _ lam (toCharacterDual F i ν SQ (height hi hK hρ g))) := by
  rw [IsIwasawaCompact.heightPower, toCharacterDual_height hG hi hν hK hρ hSQ g]

include hG hi hν hK hρ hSQ in
/-- `H_Q` is invariant under the adelic points of the unipotent radical of every standard
parabolic subgroup. -/
theorem heightPower_radical_mul {S' : Set Roots} (hS' : S' ⊆ Δ)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν SQ))
    (n : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (Standard.unipotentHom i ν S'))) (g : Points) :
    hKQ.heightPower lam ((n : Points) * g) = hKQ.heightPower lam g := by
  rw [heightPower_eq_toCharacterDual hG hi hν hK hρ hSQ hKQ,
    heightPower_eq_toCharacterDual hG hi hν hK hρ hSQ hKQ,
    Idempotence.height_radical_mul hG hi hν hK hρ hS' n g]

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
include hG hi hν hSQ in
/-- `H_Q` is invariant under `R(F)` for `R ⊆ Q`. -/
theorem heightPower_parabolicRational_mul {SR : Set Roots} (hRQ : SR ⊆ SQ)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν SQ)) {r : Points}
    (hr : r ∈ parabolicRationalImage (Standard.parabolicHom i ν SR)) (g : Points) :
    hKQ.heightPower lam (r * g) = hKQ.heightPower lam g := by
  have hr' := parabolicRationalImage_mono hG hi hν hRQ hSQ hr
  rw [mem_parabolicRationalImage_iff, rationalImage_eq_map] at hr'
  obtain ⟨z, ⟨w, rfl⟩, rfl⟩ := hr'
  rw [IsIwasawaCompact.heightPower, IsIwasawaCompact.heightPower]
  congr 2
  exact hKQ.height_rational_mul w g

include hG hi hν hK hρ hSQ in
/-- The constant term along a standard parabolic subgroup commutes with the twist by
`e^{⟨λ, H_Q⟩}`. -/
theorem constantTerm_parameterTwist {S' : Set Roots} (hS' : S' ⊆ Δ) (φ : Points → ℂ)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν SQ)) (y : Points) :
    constantTerm F i ν S' (hKQ.parameterTwist φ lam) y =
      constantTerm F i ν S' φ y * hKQ.heightPower lam y := by
  unfold constantTerm subgroupConstantTerm
  simp only [IsIwasawaCompact.parameterTwist,
    heightPower_radical_mul hG hi hν hK hρ hSQ hKQ hS', integral_mul_const]

include hG hν hSQ in
/-- **The relative truncation commutes with the twist**: for `R ⊆ Q`,
`Λ^{T,R}(φ_λ)(g) = Λ^{T,R}φ(g) e^{⟨λ, H_Q(g)⟩}`. -/
theorem relativeTruncation_parameterTwist {SR : Finset Roots} (hRQ : (SR : Set Roots) ⊆ SQ)
    (Tp : V T) (φ : Points → ℂ)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν SQ)) (g : Points) :
    relativeTruncation hG hi D hK hρ SR Tp (hKQ.parameterTwist φ lam) g =
      relativeTruncation hG hi D hK hρ SR Tp φ g * hKQ.heightPower lam g := by
  unfold relativeTruncation
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun SR' hSR' => ?_
  have hS' : (SR' : Set Roots) ⊆ Δ :=
    (Finset.coe_subset.mpr (Finset.mem_powerset.mp hSR')).trans (hRQ.trans hSQ)
  rw [mul_assoc, ← tsum_mul_right]
  congr 1
  refine tsum_congr fun c => ?_
  rw [constantTerm_parameterTwist hG hi hν hK hρ hSQ hKQ hS',
    heightPower_parabolicRational_mul hG hi hν hSQ hKQ hRQ lam
      (coe_mem_parabolicRationalImage _)]
  ring

end Heights

section Integrand

variable (SQ : Finset (characterLattice T))
  (hSQ : (SQ : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν)
  (hKQ : IsIwasawaCompact (Standard.parabolicHom i ν (SQ : Set (characterLattice T))) K)

include hν hSQ in
/-- **Twist cancellation in the Levi integrand**: for `R ⊆ Q`,
`leviTwistedPairingIntegrand … (λ + x₀) (λ' + x₀') ω φ_λ ψ_{λ'} = leviTwistedPairingIntegrand … x₀ x₀' ω φ ψ`,
because `Λ^{T,R}(φ_λ)(mk) = Λ^{T,R}φ(mk) m^λ`, `conj (m^{λ'}) = m^{λ̄'}` and
`m^{-(λ + x₀ + λ̄' + x̄₀')} m^λ m^{λ̄'} = m^{-(x₀ + x̄₀')}`. -/
theorem leviTwistedPairingIntegrand_parameterTwist {SR : Finset Roots} (hRQ : SR ⊆ SQ)
    (Tp : V T) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (β : (Fin n → ℝ) → ℝ)
    (x₀ x₀' lam lam' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ) (k : K)
    (m : AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))) :
    leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β (lam + x₀) (lam' + x₀') ω
        (hKQ.parameterTwist φ lam) (hKQ.parameterTwist ψ lam') k m =
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x₀ x₀' ω φ ψ k m := by
  have hRQ' : (SR : Set Roots) ⊆ SQ := Finset.coe_subset.mpr hRQ
  set q := map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) m with hq
  have hp (mu : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots))) :
      hKQ.heightPower mu (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots)) q *
        (k : Points)) = parameterPower F _ mu q := by
    rw [IsIwasawaCompact.heightPower, hKQ.height_eq k.2 rfl, parameterPower]
  have key : parameterPower F _ (-(lam + x₀ + parameterConj F _ (lam' + x₀'))) q *
      parameterPower F _ lam q * parameterPower F _ (parameterConj F _ lam') q =
      parameterPower F _ (-(x₀ + parameterConj F _ x₀')) q := by
    rw [← InducedInnerProductIntegrable.parameterPower_add,
      ← InducedInnerProductIntegrable.parameterPower_add]
    congr 1
    rw [map_add]
    abel
  unfold leviTwistedPairingIntegrand
  rw [← hq, relativeTruncation_parameterTwist hG hi hν D hK hρ hSQ hKQ hRQ',
    relativeTruncation_parameterTwist hG hi hν D hK hρ hSQ hKQ hRQ', hp, hp, map_mul,
    StandardParabolicFamily.conj_parameterPower, ← key]
  ring

variable (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set (characterLattice T)))))
  (Tp : V T) {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ]
    RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
  (β : (Fin n → ℝ) → ℝ)
  (x₀ x₀' lam lam' : ComplexCharacterParameter F
    (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
  (φ ψ : AdelicGroupPoints F G → ℂ)

include hν hSQ in
/-- The Levi integral of the twisted data `(λ + x₀, λ' + x₀', φ_λ, ψ_{λ'})` is that of
`(x₀, x₀', φ, ψ)`. -/
theorem leviTwistedTruncatedInnerProduct_parameterTwist (ω : V T →ₗ[ℝ] ℂ) :
    leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β (lam + x₀) (lam' + x₀')
        (hKQ.parameterTwist φ lam) (hKQ.parameterTwist ψ lam') ω =
      leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x₀ x₀' φ ψ ω := by
  unfold leviTwistedTruncatedInnerProduct
  refine Finset.sum_congr rfl fun SR hSR => ?_
  simp only [leviTwistedPairingIntegrand_parameterTwist hG hi hν D hK hρ SQ hSQ hKQ
    (Finset.mem_powerset.mp hSR)]

include hν hSQ in
/-- The Levi integrals of the twisted data converge exactly where those of the untwisted data
do. -/
theorem isLeviTwistedTruncatedInnerProductConvergent_parameterTwist_iff (ω : V T →ₗ[ℝ] ℂ) :
    IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β (lam + x₀)
        (lam' + x₀') (hKQ.parameterTwist φ lam) (hKQ.parameterTwist ψ lam') ω ↔
      IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x₀ x₀' φ ψ ω := by
  unfold IsLeviTwistedTruncatedInnerProductConvergent
  refine forall₂_congr fun SR hSR => ?_
  simp only [leviTwistedPairingIntegrand_parameterTwist hG hi hν D hK hρ SQ hSQ hKQ
    (Finset.mem_powerset.mp hSR)]

include hν hSQ in
/-- **Twist invariance of the regularized Levi integral**: `v` is the regularized value at `ω₀`
for the twisted data `(λ + x₀, λ' + x₀', φ_λ, ψ_{λ'})` exactly when it is for
`(x₀, x₀', φ, ψ)`. -/
theorem hasRegularizedLeviTruncatedInnerProduct_parameterTwist_iff (ω₀ : V T →ₗ[ℝ] ℂ) (v : ℂ) :
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β (lam + x₀) (lam' + x₀')
        (hKQ.parameterTwist φ lam) (hKQ.parameterTwist ψ lam') ω₀ v ↔
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x₀ x₀' φ ψ ω₀ v := by
  unfold HasRegularizedLeviTruncatedInnerProduct
  simp only [isLeviTwistedTruncatedInnerProductConvergent_parameterTwist_iff hG hi hν D hK hρ SQ
      hSQ hKQ,
    leviTwistedTruncatedInnerProduct_parameterTwist hG hi hν D hK hρ SQ hSQ hKQ]

include hν hSQ in
/-- The regularized Levi integrals of the twisted and the untwisted data agree. -/
theorem regularizedLeviTruncatedInnerProduct_parameterTwist (ω₀ : V T →ₗ[ℝ] ℂ) :
    regularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β (lam + x₀) (lam' + x₀')
        (hKQ.parameterTwist φ lam) (hKQ.parameterTwist ψ lam') ω₀ =
      regularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x₀ x₀' φ ψ ω₀ := by
  have hP : HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β (lam + x₀)
        (lam' + x₀') (hKQ.parameterTwist φ lam) (hKQ.parameterTwist ψ lam') ω₀ =
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x₀ x₀' φ ψ ω₀ :=
    funext fun v => propext (hasRegularizedLeviTruncatedInnerProduct_parameterTwist_iff hG hi hν D
      hK hρ SQ hSQ hKQ μM Tp e β x₀ x₀' lam lam' φ ψ ω₀ v)
  unfold regularizedLeviTruncatedInnerProduct
  rw [hP]

end Integrand

section Regularized

variable (SQ : Finset (characterLattice T)) (hSQ : SQ ⊆ simpleFinset ν hG hi)
  (hKQ : IsIwasawaCompact (Standard.parabolicHom i ν (SQ : Set (characterLattice T))) K)
  (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set (characterLattice T)))))
  [SFinite μM] (Tp : V T) {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ]
    RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
  (β : (Fin n → ℝ) → ℝ)
  (x₀ x₀' lam lam' : ComplexCharacterParameter F
    (Standard.parabolicScheme i ν (SQ : Set (characterLattice T))))
  (φ ψ : AdelicGroupPoints F G → ℂ)

include hν hSQ in
/-- **Regularized value for twisted data from convergence for untwisted data.** If the
continuation of the Levi integral of `(x₀, x₀', φ, ψ)` has a value at some point and its integrals
converge absolutely on a set `W ∋ ω₀` open in linear coordinates, then the value at `ω₀` of the
integral of `(x₀, x₀', φ, ψ)` is a regularized value at `ω₀` of the Levi integral of the twisted
data `(λ + x₀, λ' + x₀', φ_λ, ψ_{λ'})`. -/
theorem hasRegularizedLeviTruncatedInnerProduct_parameterTwist_of_convergent
    (h₁ : ∃ (ω₁ : V T →ₗ[ℝ] ℂ) (v₁ : ℂ),
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x₀ x₀' φ ψ ω₁ v₁)
    {W : Set (V T →ₗ[ℝ] ℂ)}
    (hWo : ∀ (N : ℕ) (c : (Fin N → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (c ⁻¹' W))
    {ω₀ : V T →ₗ[ℝ] ℂ} (hω₀ : ω₀ ∈ W)
    (hW : ∀ ω ∈ W,
      IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x₀ x₀' φ ψ ω) :
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β (lam + x₀) (lam' + x₀')
        (hKQ.parameterTwist φ lam) (hKQ.parameterTwist ψ lam') ω₀
      (leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x₀ x₀' φ ψ ω₀) := by
  have hSQ' : (SQ : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun α hα => by simpa using hSQ hα
  rw [hasRegularizedLeviTruncatedInnerProduct_parameterTwist_iff hG hi hν D hK hρ SQ hSQ' hKQ]
  exact hasRegularizedLeviTruncatedInnerProduct_of_convergent hG hi hν D hK hρ μM Tp e β x₀ x₀'
    hSQ φ ψ h₁ hWo hω₀ hW

end Regularized

end Langlands.Global.ArthurTruncation
