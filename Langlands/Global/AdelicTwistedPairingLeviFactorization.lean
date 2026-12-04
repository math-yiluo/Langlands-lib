import Langlands.Global.AdelicTwistedPairingSplitCentreIdentities
import Langlands.Global.AdelicStandardFamilyLeviWeightIntegral
import Langlands.Global.AdelicSplitCentreWeightedQuotient
import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof

/-! # The `R`-term of `I_Q` as a multiple of the `R`-term of the Levi integral

Let `R ⊆ Q` be standard parabolic subgroups and `φ`, `ψ` continuous functions on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` on which the split centre `A_Q` of `M_Q(𝔸)` acts by `a ↦ a^x`,
`a ↦ a^{x'}`. Let the Haar measure `μ₁` of `G(𝔸)¹` satisfy `dg = dμ₁ · d𝔞_G`, let the Haar
measure `μ_M` of `M_Q(𝔸)` be compatible with the Haar measure of `G(𝔸)` for the Iwasawa
decomposition, and let the Levi weight `β` on `ℝ^n ≅ 𝔞_Q` be measurable with `∫ β = 1`. For
`ω ∈ 𝔞_{0,ℂ}^*` with `Re ex(α^∨) < 0` for all `α ∈ Δ_0 ∖ Δ_0^Q` (`ex = coneExponent`), the
module proves in the canonical standard parabolic family that the integral over `R(F) \ G(𝔸)¹`
of the `R`-term of Lapid's integral `I_Q(φ, ψ, τ̂_Q, T, ω)` converges as soon as the `R`-term of
the weighted Levi integral with these measures and this weight does, and is `coneFactor` times
that term (`integrable_and_integral_twistedPairingIntegrand_family`). This is one term, at one `ω` in the
domain of convergence, of the signed factorization of `I_Q` through the Levi integral; Lapid
2011, §7 (p.324), states the factor without the sign `(−1)^{dim 𝔞_Q^G}` for the signed summands
`(−1)^{dim 𝔞_Q^G} I_Q` of `J_1(T, ω)`.

The proof integrates the function `Φ(g) = F(g) θ(Y_G(g)) / E(Y_G(g))` over `R(F) \ G(𝔸)` in two
ways: `F` is the integrand, `Y_G` are the central coordinates, `E` the central factor and `θ` a
function on `ℝ^m` with integral `1`. In the coordinates `G(𝔸) = G(𝔸)¹ × 𝔞_G` the integral is
`∫_{R(F) \ G(𝔸)¹} F`; in the Iwasawa coordinates of `Q` it is
`(∫ Θ) · ∫_{K × (R ∩ M_Q)(F) \ M_Q(𝔸)} β(Y(m)) m^{−(x + x̄')} κ(m, k)` with the cone weight `Θ`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical CompactlySupported

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

/-- For a jointly measurable kernel `κ` on `G(𝔸) × G(𝔸)`, a parameter `λ` and homomorphisms
`l : M → P`, `j : M → G`, the function `(k, m) ↦ l(m)^λ κ(j(m), k)` is measurable on
`K × M(𝔸)`. -/
theorem measurable_parameterPower_mul_kernel {F : Type} [Field F] [NumberField F]
    {G P M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
    [IsAffine M.X.left] {K : Subgroup (AdelicGroupPoints F G)}
    {Ker : AdelicGroupPoints F G → AdelicGroupPoints F G → ℂ}
    (hKm : Measurable fun q : AdelicGroupPoints F G × AdelicGroupPoints F G => Ker q.1 q.2)
    (lam : ComplexCharacterParameter F P) (l : M ⟶ P) (j : M ⟶ G) :
    Measurable fun z : K × AdelicGroupPoints F M =>
      parameterPower F P lam (map F M P l z.2) *
        Ker (map F M G j z.2) (z.1 : AdelicGroupPoints F G) := by
  have hpm : Measurable fun mm : AdelicGroupPoints F M =>
      parameterPower F P lam (map F M P l mm) :=
    ((InducedInnerProductIntegrable.continuous_parameterPower lam).comp
      (map F M P l).continuous).measurable
  exact (hpm.comp measurable_snd).mul
    (hKm.comp (((map F M G j).continuous.measurable.comp measurable_snd).prodMk
      (measurable_subtype_coe.comp measurable_fst)))

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces SplitCentreCoordinates
  Langlands.Automorphic.GroupSchemeFunctions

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
local notation "Δf" => simpleFinset ν hG hi
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))

variable {m n : ℕ}

/-! ### The coordinates of `H_Q(m)` and the Levi kernel with its central exponent -/

/-- The coordinates `Y(m) ∈ ℝ^n` of `H_Q(m)`, `m ∈ M_Q(𝔸)`, dual to the basis `e` of
`X^*(Q) ⊗ ℝ`. -/
def leviSplitCoordinates (SQ : Finset Roots)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P Q[SQ]))
    (mm : AdelicGroupPoints F M[SQ]) : Fin n → ℝ :=
  parameterCoordinates F ((𝓕).P Q[SQ]) e (characterLog F ((𝓕).P Q[SQ])
    (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) mm))

theorem measurable_leviSplitCoordinates (SQ : Finset Roots)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P Q[SQ])) :
    Measurable (leviSplitCoordinates hG hi hν SQ e) :=
  ((InducedInnerProductIntegrable.continuous_parameterCoordinates e).comp
    ((continuous_characterLog F ((𝓕).P Q[SQ])).comp
      (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])).continuous)).measurable

/-- The coordinates of `H_Q` are left invariant under `M_Q(𝔸)¹`. -/
theorem leviSplitCoordinates_mul_left (SQ : Finset Roots)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P Q[SQ]))
    {g₀ : AdelicGroupPoints F M[SQ]} (hg₀ : g₀ ∈ normOneSubgroup F M[SQ])
    (mm : AdelicGroupPoints F M[SQ]) :
    leviSplitCoordinates hG hi hν SQ e (g₀ * mm) = leviSplitCoordinates hG hi hν SQ e mm := by
  unfold leviSplitCoordinates
  rw [InducedInnerProductIntegrable.characterLog_map_mul_left _ hg₀]

/-- The product `m^{−(x + x̄')} κ(m, g)` of the central exponent and the kernel of the Levi
pairing, for `m ∈ M_Q(𝔸)` and `g ∈ G(𝔸)`. -/
def leviCentralKernel (SR SQ : Finset Roots) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ)
    (x x' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (g : Points)
    (mm : AdelicGroupPoints F M[SQ]) : ℂ :=
  parameterPower F ((𝓕).P Q[SQ]) (-(x + parameterConj F ((𝓕).P Q[SQ]) x'))
      (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) mm) *
    leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ (map F M[SQ] G ι[SQ] mm) g

/-- The Levi kernel with its central exponent is jointly measurable on `K × M_Q(𝔸)`. -/
theorem measurable_leviCentralKernel {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ Δf)
    (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ} (hφm : Measurable φ) (hψm : Measurable ψ)
    (hφ : ∀ S ⊆ SR, ∀ r ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)), ∀ g,
      φ (r * g) = φ g)
    (hψ : ∀ S ⊆ SR, ∀ r ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)), ∀ g,
      ψ (r * g) = ψ g)
    (x x' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) :
    Measurable fun z : K × AdelicGroupPoints F M[SQ] =>
      leviCentralKernel hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' (z.1 : Points) z.2 := by
  have hKm := measurable_leviPairingKernel hG hi hν D hK hρ hRQ hSQ Tp ω hφm hψm hφ hψ
  unfold leviCentralKernel
  exact measurable_parameterPower_mul_kernel hKm
    (-(x + parameterConj F ((𝓕).P Q[SQ]) x')) ((𝓕).l Q[SQ]) ι[SQ]

include hν in
/-- The Levi kernel with its central exponent is left invariant under the rational points of
`M_Q` whose image in `G(𝔸)` lies in `R(F)`. -/
theorem leviCentralKernel_rational_mul {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ Δf)
    (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφ : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ g,
      φ (r * g) = φ g)
    (hψ : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ g,
      ψ (r * g) = ψ g)
    (x x' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (g : Points)
    {g₀ : AdelicGroupPoints F M[SQ]} (hg₀ : g₀ ∈ rationalSubgroup F M[SQ])
    (hg₀R : map F M[SQ] G ι[SQ] g₀ ∈
      rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)))
    (mm : AdelicGroupPoints F M[SQ]) :
    leviCentralKernel hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' g (g₀ * mm) =
      leviCentralKernel hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' g mm := by
  unfold leviCentralKernel
  rw [InducedInnerProductIntegrable.parameterPower_map_mul_left _ _
    (rationalSubgroup_le_normOneSubgroup F M[SQ] hg₀), map_mul,
    leviPairingKernel_rational_mul hG hi hν D hK hρ hRQ hSQ Tp ω hφ hψ hg₀R]

/-- The Levi kernel with its central exponent is invariant under the positive points of the
split component of `M_Q`: its value at `n b` is its value at `n`. -/
theorem leviCentralKernel_mul_positivePointMap {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ Δf) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (x x' : ComplexCharacterParameter F ((𝓕).P Q[SQ]))
    (hφx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ], ∀ g : Points,
      φ (map F M[SQ] G ι[SQ] a * g) =
        parameterPower F ((𝓕).P Q[SQ]) x (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) * φ g)
    (hψx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ], ∀ g : Points,
      ψ (map F M[SQ] G ι[SQ] a * g) =
        parameterPower F ((𝓕).P Q[SQ]) x' (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) * ψ g)
    (g : Points) (mm : AdelicGroupPoints F M[SQ]) (b' : intrinsicSubgroup F ((𝓕).A Q[SQ])) :
    leviCentralKernel hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' g
        (mm * positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b') =
      leviCentralKernel hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' g mm := by
  have hcA : IsCentral ((𝓕).a Q[SQ]) := ((𝓕).isCompatible Q[SQ]).splitComponent.1.2
  rw [← (positivePointMap_commute F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) hcA b' mm).eq]
  exact parameterPower_mul_leviPairingKernel_positivePointMap_mul hG hi hν D hK hρ hRQ hSQ Tp ω
    hφc hψc hφinv hψinv x x' hφx hψx b' mm g

/-- The integrand of the `R`-term of the weighted Levi integral, written with the coordinates
`leviSplitCoordinates` and the kernel `leviCentralKernel`. -/
theorem leviWeightedIntegrand_eq (SR SQ : Finset Roots) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    (φ ψ : Points → ℂ) (x x' : ComplexCharacterParameter F ((𝓕).P Q[SQ]))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P Q[SQ])) (β : (Fin n → ℝ) → ℝ)
    (k : Points) (mm : AdelicGroupPoints F M[SQ]) :
    (β (parameterCoordinates F ((𝓕).P Q[SQ]) e (characterLog F ((𝓕).P Q[SQ])
          (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) mm))) : ℂ) *
        parameterPower F ((𝓕).P Q[SQ]) (-(x + parameterConj F ((𝓕).P Q[SQ]) x'))
          (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) mm) *
        leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
          (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ])
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) mm)) k =
      (β (leviSplitCoordinates hG hi hν SQ e mm) : ℂ) *
        leviCentralKernel hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' k mm := by
  unfold leviSplitCoordinates leviCentralKernel
  rw [mul_assoc, ← InducedInnerProductIntegrable.map_comp_apply]

/-! ### The main identity -/

variable {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {a₀ : A₀.toGrp ⟶ G}
  (ha₀ : IsSplitComponent a₀) (f₀ : A₀ ⟶ T) [Mono (CommGroupScheme.groupHom f₀).hom.hom.left]
  (hf₀ : CommGroupScheme.groupHom f₀ ≫ i = a₀)
  (b : Basis (Fin m) ℝ (relativeCentralDirections i))
  {I₀ : Type} [Fintype I₀] (e₀ : A₀.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I₀)
  (hres : Function.Injective (characterRestrict a₀))
  [(characterRestrict a₀).range.FiniteIndex]

include ha₀ f₀ hf₀ e₀ hres in
set_option maxHeartbeats 1600000 in
/-- **The `R`-term of `I_Q` in the canonical family.** Let `R ⊆ Q` be standard parabolic
subgroups (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), `φ`, `ψ` continuous functions on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` on which the split centre `A_Q` of `M_Q(𝔸)` acts by `a ↦ a^x`,
`a ↦ a^{x'}`. Let `μ₁` be a Haar measure of `G(𝔸)¹` with `dg = dμ₁ · d𝔞_G` for the basis `b` of
`𝔞_G` (hypotheses `hs`, `hCc`), `μ_M` a Haar measure of `M_Q(𝔸)` compatible with the Haar measure
of `G(𝔸)` for the Iwasawa decomposition, `Γ'` the subgroup `R(F)` of `G(𝔸)¹` and `Γ_M` the
subgroup of the points of `M_Q(F)` whose image in `G(𝔸)` lies in `R(F)`. Let `β` be a measurable
weight on `ℝ^n` with `∫ β = 1` and `ω ∈ 𝔞_{0,ℂ}^*` with `Re ex(α^∨) < 0` for all
`α ∈ Δ_0 ∖ Δ_0^Q` (`ex = coneExponent`). If the integrand
`β(Y(m)) m^{−(x + x̄')} κ(m, k)` of the `R`-term of the weighted Levi integral is integrable on
`K × Γ_M \ M_Q(𝔸)`, then the integrand `F` of the `R`-term of `I_Q` is integrable on
`Γ' \ G(𝔸)¹` for the quotient of `μ₁`, and its integral is `coneFactor` times the integral of
the Levi integrand. -/
theorem integrable_and_integral_twistedPairingIntegrand_family
    {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ Δf) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {φ ψ : Points → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (x x' : ComplexCharacterParameter F ((𝓕).P Q[SQ]))
    (hφx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ], ∀ g : Points,
      φ (map F M[SQ] G ι[SQ] a * g) =
        parameterPower F ((𝓕).P Q[SQ]) x (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) * φ g)
    (hψx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ], ∀ g : Points,
      ψ (map F M[SQ] G ι[SQ] a * g) =
        parameterPower F ((𝓕).P Q[SQ]) x' (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) * ψ g)
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (hbc : ∀ r, (b r : V T) = c r)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure]
    (s : (Fin m → ℝ) → Points)
    (hs : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • (b r : V T)))
    (hCc : ∀ f : C_c(Points, ℂ), ∫ g, f g ∂(Measure.haar : Measure Points) =
      ∫ y, ∫ x, f ((x : Points) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ)))
    (Γ' : Subgroup (normOneSubgroup F G)) (hΓ' : IsDiscrete (Γ' : Set (normOneSubgroup F G)))
    (hΓ'mem : ∀ g : Points, g ∈ Γ'.map (normOneSubgroup F G).subtype ↔
      g ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)))
    (μM : Measure (AdelicGroupPoints F M[SQ])) (hμMh : μM.IsHaarMeasure)
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact ((𝓕).p Q[SQ]) ((𝓕).iU Q[SQ])
      ((𝓕).l Q[SQ]) μM)
    (ΓM : Subgroup (AdelicGroupPoints F M[SQ]))
    (hΓM : IsDiscrete (ΓM : Set (AdelicGroupPoints F M[SQ])))
    (hΓMr : ΓM ≤ rationalSubgroup F M[SQ])
    (hΓM₁ : ∀ g₀ ∈ ΓM, map F M[SQ] G ι[SQ] g₀ ∈
      rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)))
    (hΓM₂ : ∀ g₀ ∈ rationalSubgroup F M[SQ], map F M[SQ] G ι[SQ] g₀ ∈
      rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) → g₀ ∈ ΓM)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P Q[SQ])) {β : (Fin n → ℝ) → ℝ}
    (hβm : Measurable β) (hβ1 : ∫ y, β y = 1)
    (hz : ∀ α : ↥(Δf \ SQ),
      (coneExponent hG hi D SQ (Q[SQ]).val x x' ω (corootVector D α.1)).re < 0)
    (hLevi : Integrable (fun z : K × LeftCosetSpace ΓM =>
        (β (parameterCoordinates F ((𝓕).P Q[SQ]) e (characterLog F ((𝓕).P Q[SQ])
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out))) : ℂ) *
          parameterPower F ((𝓕).P Q[SQ]) (-(x + parameterConj F ((𝓕).P Q[SQ]) x'))
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out) *
          leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
            (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ])
              (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out)) (z.1 : Points))
      ((compactHaarProbability F G K hK.isCompact).prod
        (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM))) :
    Integrable (fun q : LeftCosetSpace Γ' =>
        twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ
          ((q.out : normOneSubgroup F G) : Points))
        (LeftCosetSpace.discreteQuotientMeasure Γ' hΓ' μ₁) ∧
      ∫ q : LeftCosetSpace Γ', twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ
          ((q.out : normOneSubgroup F G) : Points)
          ∂(LeftCosetSpace.discreteQuotientMeasure Γ' hΓ' μ₁) =
        coneFactor hG hi D SQ (Q[SQ]).val e c x x' Tp ω *
          ∫ z : K × LeftCosetSpace ΓM,
            (β (parameterCoordinates F ((𝓕).P Q[SQ]) e (characterLog F ((𝓕).P Q[SQ])
                (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out))) : ℂ) *
              parameterPower F ((𝓕).P Q[SQ]) (-(x + parameterConj F ((𝓕).P Q[SQ]) x'))
                (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out) *
              leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
                (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ])
                  (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out)) (z.1 : Points)
            ∂((compactHaarProbability F G K hK.isCompact).prod
              (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM)) := by
  have := hμMh
  have hSR : SR ⊆ Δf := hRQ.trans hSQ
  have hle : Q[SR] ≤ Q[SQ] := by
    change (SR : Set Roots) ∩ Δ ⊆ (SQ : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  have hJ := finsetIndex_val_eq hG hi hν hSQ
  have hfamR : rationalImage F ((𝓕).p Q[SR]) =
      rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) :=
    rationalImage_familyParabolic hG hi hν hSR
  -- invariance of `φ`, `ψ`
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφinv).2
  have hψU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hψinv).2
  have hφP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφinv).1
  have hψP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hψinv).1
  -- the integrand
  have hFm : Measurable (twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ) :=
    measurable_twistedPairingIntegrand hG hi hν D hK hρ hRQ hSQ Tp ω hφc.measurable
      hψc.measurable hφU hψU
  have hFR : ∀ g₀ ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ g,
      twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ (g₀ * g) =
        twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ g := by
    intro g₀ hg₀ g
    exact twistedPairingIntegrand_rationalParabolic_mul hG hi hν D hK hρ hRQ hSQ Tp ω
      (fun a ha y => hφP a ((mem_parabolicRationalSubgroup_iff a).mp ha) y)
      (fun a ha y => hψP a ((mem_parabolicRationalSubgroup_iff a).mp ha) y)
      ⟨g₀, rationalImage_le_rationalSubgroup _ hg₀⟩
      ((mem_parabolicRationalSubgroup_iff _).mpr hg₀) g
  obtain ⟨θ, hθm, hθi, hθ1⟩ := Langlands.Analysis.exists_measurable_integrable_integral_eq_one m
  have hYcm : Measurable (centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres) :=
    (continuous_centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres).measurable
  have hEm := measurable_centralFactor (i := i) (ν := ν) (Q[SQ]).val x x' ω c
  -- the discrete subgroup of `G(𝔸)`
  have hΓr : Γ'.map (normOneSubgroup F G).subtype ≤ rationalSubgroup F G := fun g hg =>
    rationalImage_le_rationalSubgroup _ ((hΓ'mem g).mp hg)
  have hΓd : IsDiscrete ((Γ'.map (normOneSubgroup F G).subtype : Subgroup Points) :
      Set Points) := (isDiscrete_rationalSubgroup F G).mono hΓr
  -- the integral over `Γ' \ G(𝔸)¹` as an integral over `Γ \ G(𝔸)`
  obtain ⟨hiff, hint⟩ := integrable_integral_quotient_iff_normOne_of_central hG ha₀
    hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres μ₁ s hs hCc Γ' hΓ' hΓd hFm
    (fun g₀ hg₀ g => hFR g₀ ((hΓ'mem g₀).mp hg₀) g) hEm
    (centralFactor_ne_zero (i := i) (ν := ν) (Q[SQ]).val x x' ω c)
    (fun y g => twistedPairingIntegrand_centralPoint_mul hG hi hν D hK hρ ha₀ f₀ hf₀ b e₀ hRQ
      hSQ Tp ω hφc hψc hφinv hψinv x x' hφx hψx hbc y g) hθm hθ1
  -- the split component of `M_Q`
  have hMred : IsConnectedReductive M[SQ] := ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive
  have : IsAffineHom M[SQ].X.hom := hMred.isAffineHom
  have haQ : IsSplitComponent ((𝓕).a Q[SQ]) := ((𝓕).isCompatible Q[SQ]).splitComponent
  have hl : IsRationalLeviSubgroup ((𝓕).l Q[SQ]) := ((𝓕).isCompatible Q[SQ]).levi
  obtain ⟨I, hIfin, ⟨eA⟩⟩ := haQ.1.1.1
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨hiA, hfi⟩ := characterRestriction F M[SQ] hMred ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) haQ
  have := hfi
  have hcA : IsCentral ((𝓕).a Q[SQ]) := haQ.1.2
  -- the cone weight
  obtain ⟨hΘi, hΘint⟩ := integrable_and_integral_coneWeight_eq hG hi hν D hSQ (Q[SQ]).val hJ e
    hc hspan x x' ω Tp hz hθi
  have hβ1' : ∫ y, ((β y : ℝ) : ℂ) = 1 := by
    rw [integral_complex_ofReal, hβ1, Complex.ofReal_one]
  have hβ' : Integrable (fun z : K × LeftCosetSpace ΓM =>
      (β (leviSplitCoordinates hG hi hν SQ e z.2.out) : ℂ) *
        leviCentralKernel hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' (z.1 : Points) z.2.out)
      (Measure.prod (compactHaarProbability F G K hK.isCompact)
        (LeftCosetSpace.discreteQuotientMeasure ΓM hΓM μM)) :=
    hLevi.congr (Filter.Eventually.of_forall fun z =>
      leviWeightedIntegrand_eq hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' e β (z.1 : Points) z.2.out)
  -- the integral over `Γ \ G(𝔸)` in the Iwasawa coordinates of `Q`
  obtain ⟨h1, h2⟩ := StandardParabolicFamily.integrable_and_integral_quotient_of_levi_weight
    (𝓕) hle hK.isCompact μM hμM (Γ'.map (normOneSubgroup F G).subtype) hΓd
    (fun g => by rw [hfamR]; exact hΓ'mem g) ΓM hΓM hΓMr
    (fun g₀ hg₀ => by rw [hfamR]; exact hΓM₁ g₀ hg₀)
    (fun g₀ hg₀ h => hΓM₂ g₀ hg₀ (by rw [← hfamR]; exact h))
    ((𝓕).a Q[SQ]) hiA I eA hcA
    (InducedInnerProductGram.torusCoordinateHomeomorph ((𝓕).l Q[SQ]) e ((𝓕).A Q[SQ])
      ((𝓕).a Q[SQ]) hiA I eA hl)
    (InducedInnerProductGram.torusCoordinateHomeomorph_mul ((𝓕).l Q[SQ]) e ((𝓕).A Q[SQ])
      ((𝓕).a Q[SQ]) hiA I eA hl)
    (Y := leviSplitCoordinates hG hi hν SQ e) (measurable_leviSplitCoordinates hG hi hν SQ e)
    (fun g₀ hg₀ mm => leviSplitCoordinates_mul_left hG hi hν SQ e
      (rationalSubgroup_le_normOneSubgroup F M[SQ] (hΓMr hg₀)) mm)
    (fun n₁ b' => by
      rw [leviSplitCoordinates_mul_left hG hi hν SQ e n₁.2]
      exact (InducedInnerProductGram.torusCoordinateHomeomorph_apply ((𝓕).l Q[SQ]) e
        ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) hiA I eA hl b').symm)
    (G₀ := fun k mm => leviCentralKernel hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' (k : Points) mm)
    (measurable_leviCentralKernel hG hi hν D hK hρ hRQ hSQ Tp ω hφc.measurable hψc.measurable
      hφU hψU x x')
    (fun k g₀ hg₀ mm => leviCentralKernel_rational_mul hG hi hν D hK hρ hRQ hSQ Tp ω hφP hψP
      x x' (k : Points) (hΓMr hg₀) (hΓM₁ g₀ hg₀) mm)
    (fun k n₁ b' => leviCentralKernel_mul_positivePointMap hG hi hν D hK hρ hRQ hSQ Tp ω hφc hψc
      hφinv hψinv x x' hφx hψx (k : Points) (n₁ : AdelicGroupPoints F M[SQ]) b')
    (β := fun y => ((β y : ℝ) : ℂ))
    (Θ := coneWeight hG hi hν D hSQ (Q[SQ]).val hJ e hc hspan x x' ω Tp θ)
    (Complex.measurable_ofReal.comp hβm) hβ1' hβ'
    (measurable_coneWeight hG hi hν D hSQ (Q[SQ]).val hJ e hc hspan x x' ω Tp hθm) hΘi
    (Φ := fun g => twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ g *
      (θ (centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres g) /
        centralFactor (Q[SQ]).val x x' ω c
          (centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres g)))
    (hFm.mul ((hθm.comp hYcm).div (hEm.comp hYcm)))
    (by
      rintro d ⟨n₀, hn₀, rfl⟩ g
      have h1 := centralCoordinate_normOne_mul hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres n₀ g
      have h2 := hFR _ ((hΓ'mem _).mp ⟨n₀, hn₀, rfl⟩) g
      change twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ ((n₀ : Points) * g) *
        (θ (centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres
            ((n₀ : Points) * g)) /
          centralFactor (Q[SQ]).val x x' ω c
            (centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres
              ((n₀ : Points) * g))) = _
      rw [h1]
      exact congrArg (· * _) h2)
    (by
      intro u g
      have h1 := centralCoordinate_eq_of_height_eq hG hi hν D hK hρ ha₀ f₀ hf₀ b e₀ hres
        (height_familyRadical_mul hG hi hν hK hρ u g)
      have h2 := twistedPairingIntegrand_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp ω hφc hψc
        hφinv hψinv u g
      change twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ ((u : Points) * g) *
        (θ (centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres ((u : Points) * g)) /
          centralFactor (Q[SQ]).val x x' ω c
            (centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres
              ((u : Points) * g))) = _
      rw [h1]
      exact congrArg (· * _) h2)
    (fun k mm => inverseModulus_mul_twistedPairingIntegrand_eq hG hi hν D hK hρ ha₀ f₀ hf₀ b e₀
      hres SR hSQ e hc hspan hbc x x' ω Tp φ ψ θ mm k.2)
  refine ⟨hiff.mp h1, hint.symm.trans (h2.trans ?_)⟩
  rw [hΘint, hθ1, mul_one]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
    (leviWeightedIntegrand_eq hG hi hν D hK hρ SR SQ Tp ω φ ψ x x' e β (z.1 : Points)
      z.2.out).symm)

include ha₀ f₀ hf₀ e₀ hres in
set_option maxHeartbeats 1600000 in
/-- **The `R`-term of `I_Q`.** The statement of
`integrable_and_integral_twistedPairingIntegrand_family` for the standard Levi and parabolic
subgroups of a set `J` of characters equal to the index set of `Q` in the canonical family, so
that it applies to `J = SQ`: the discrete subgroups are the rational points `R(F)` of `G(𝔸)¹`
(`parabolicNormOneSubgroup`) and `(R ∩ M_Q)(F)` (`leviParabolicRationalSubgroup`). -/
theorem integrable_and_integral_twistedPairingIntegrand_of_eq
    {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ Δf) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {φ ψ : Points → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (J : Set Roots) (hJ : J = (Q[SQ]).val)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J))
    (hφx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν J),
      ∀ g : Points,
        φ (map F _ G (Standard.parabolicHom i ν J)
            (map F _ _ (Standard.leviToParabolic i ν J) a) * g) =
          parameterPower F _ x (map F _ _ (Standard.leviToParabolic i ν J) a) * φ g)
    (hψx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν J),
      ∀ g : Points,
        ψ (map F _ G (Standard.parabolicHom i ν J)
            (map F _ _ (Standard.leviToParabolic i ν J) a) * g) =
          parameterPower F _ x' (map F _ _ (Standard.leviToParabolic i ν J) a) * ψ g)
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (hbc : ∀ r, (b r : V T) = c r)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure]
    (s : (Fin m → ℝ) → Points)
    (hs : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • (b r : V T)))
    (hCc : ∀ f : C_c(Points, ℂ), ∫ g, f g ∂(Measure.haar : Measure Points) =
      ∫ y, ∫ x, f ((x : Points) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ)))
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν J))) (hμMh : μM.IsHaarMeasure)
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact (Standard.parabolicHom i ν J)
      (Standard.unipotentToParabolic i ν J) (Standard.leviToParabolic i ν J) μM)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {β : (Fin n → ℝ) → ℝ} (hβm : Measurable β) (hβ1 : ∫ y, β y = 1)
    (hz : ∀ α : ↥(Δf \ SQ), (coneExponent hG hi D SQ J x x' ω (corootVector D α.1)).re < 0)
    (hLevi : Integrable (fun z : K × LeftCosetSpace
          (leviParabolicRationalSubgroup i ν (SR : Set Roots) J) =>
        (β (parameterCoordinates F _ e (characterLog F _
            (map F _ _ (Standard.leviToParabolic i ν J) z.2.out))) : ℂ) *
          parameterPower F _ (-(x + parameterConj F _ x'))
            (map F _ _ (Standard.leviToParabolic i ν J) z.2.out) *
          leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
            (map F _ G (Standard.parabolicHom i ν J)
              (map F _ _ (Standard.leviToParabolic i ν J) z.2.out)) (z.1 : Points))
      ((compactHaarProbability F G K hK.isCompact).prod
        (leviParabolicQuotientMeasure i ν (SR : Set Roots) J μM))) :
    Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SR : Set Roots)) =>
        twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ
          ((q.out : normOneSubgroup F G) : Points))
        (parabolicNormOneQuotientMeasure i ν (SR : Set Roots) μ₁) ∧
      ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SR : Set Roots)),
          twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ
            ((q.out : normOneSubgroup F G) : Points)
          ∂(parabolicNormOneQuotientMeasure i ν (SR : Set Roots) μ₁) =
        coneFactor hG hi D SQ J e c x x' Tp ω *
          ∫ z : K × LeftCosetSpace (leviParabolicRationalSubgroup i ν (SR : Set Roots) J),
            (β (parameterCoordinates F _ e (characterLog F _
                (map F _ _ (Standard.leviToParabolic i ν J) z.2.out))) : ℂ) *
              parameterPower F _ (-(x + parameterConj F _ x'))
                (map F _ _ (Standard.leviToParabolic i ν J) z.2.out) *
              leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
                (map F _ G (Standard.parabolicHom i ν J)
                  (map F _ _ (Standard.leviToParabolic i ν J) z.2.out)) (z.1 : Points)
            ∂((compactHaarProbability F G K hK.isCompact).prod
              (leviParabolicQuotientMeasure i ν (SR : Set Roots) J μM)) := by
  subst hJ
  have hmapι : ∀ a : AdelicGroupPoints F M[SQ],
      map F _ G (Standard.parabolicHom i ν (Q[SQ]).val)
        (map F _ _ (Standard.leviToParabolic i ν (Q[SQ]).val) a) = map F M[SQ] G ι[SQ] a :=
    fun a => (InducedInnerProductIntegrable.map_comp_apply ((𝓕).l Q[SQ]) ((𝓕).p Q[SQ]) a).symm
  have hΓ'mem : ∀ g : Points,
      g ∈ (parabolicNormOneSubgroup i ν (SR : Set Roots)).map (normOneSubgroup F G).subtype ↔
        g ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) := by
    intro g
    constructor
    · rintro ⟨n₀, hn₀, rfl⟩
      obtain ⟨w, hw, hwa⟩ :=
        Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp hn₀).2)
      have h := (mem_parabolicRationalSubgroup_iff w).mp hw
      have hwa' : (w : Points) = (n₀ : Points) := hwa
      have h' : (n₀ : Points) ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) :=
        hwa' ▸ h
      exact h'
    · intro hg
      have hgr : g ∈ rationalSubgroup F G := rationalImage_le_rationalSubgroup _ hg
      refine ⟨⟨g, rationalSubgroup_le_normOneSubgroup F G hgr⟩,
        Subgroup.mem_inf.mpr ⟨?_, Subgroup.mem_comap.mpr ?_⟩, rfl⟩
      · exact (InducedInnerProductIntegrable.mem_rationalNormOneSubgroup_iff _).mpr hgr
      · exact Subgroup.mem_map.mpr ⟨⟨g, hgr⟩, (mem_parabolicRationalSubgroup_iff _).mpr hg, rfl⟩
  have hΓM₁ : ∀ g₀ ∈ leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val,
      map F M[SQ] G ι[SQ] g₀ ∈
        rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) := by
    intro g₀ hg₀
    obtain ⟨w, hw, hwa⟩ :=
      Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp hg₀).2)
    have h := (mem_parabolicRationalSubgroup_iff w).mp hw
    have hwa' : (w : Points) = map F M[SQ] G ι[SQ] g₀ := hwa
    rw [← hwa']
    exact h
  have hΓM₂ : ∀ g₀ ∈ rationalSubgroup F M[SQ], map F M[SQ] G ι[SQ] g₀ ∈
      rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) →
      g₀ ∈ leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val := by
    intro g₀ hg₀ hR
    refine Subgroup.mem_inf.mpr ⟨hg₀, Subgroup.mem_comap.mpr ?_⟩
    exact Subgroup.mem_map.mpr ⟨⟨_, rationalImage_le_rationalSubgroup _ hR⟩,
      (mem_parabolicRationalSubgroup_iff _).mpr hR, rfl⟩
  exact integrable_and_integral_twistedPairingIntegrand_family hG hi hν D hK hρ ha₀ f₀ hf₀ b e₀
    hres hRQ hSQ Tp ω hφc hψc hφinv hψinv x x'
    (fun a ha g => by rw [← hmapι]; exact hφx a ha g)
    (fun a ha g => by rw [← hmapι]; exact hψx a ha g)
    hc hspan hbc μ₁ s hs hCc (parabolicNormOneSubgroup i ν (SR : Set Roots))
    (isDiscrete_parabolicNormOneSubgroup i ν _) hΓ'mem μM hμMh hμM
    (leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val)
    (isDiscrete_leviParabolicRationalSubgroup i ν _ _) inf_le_left hΓM₁ hΓM₂ e hβm hβ1 hz hLevi

end Langlands.Global.ArthurTruncation
