import Langlands.Representation.RealReductive.CartanSubgroupStatement
import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.InducedCartanCharacterStatement
import Langlands.Representation.RealReductive.InvariantIntegralExtensionStatement
import Langlands.Representation.RealReductive.Tempered

/-!
# Fourier coefficients of the invariant integral on a Cartan subgroup

For connected real points, this module states absolute integrability of the Schwartz
pairing with a regular tempered character and the expression of each Fourier coefficient
of the extended invariant integral as a finite combination of such pairings. The inducing
parameters use the character transferred to the imaginary-root cover. See Shelstad 1979,
Lemma 5.3, printed pp. 40–41, and Bouaziz 1994, §3.3, printed pp. 581–582.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped Langlands.RealReductive InnerProductSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

/-- The inverse image of `T = H ∩ K` in the ρ-cover of `H` for the root set `Φ`.
For the positive imaginary roots this is the compact factor of the imaginary-root cover. -/
def rhoCoverCompactPart (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) : Subgroup (R.rhoCover 𝔥 Φ) :=
  (R.cartanCompactPart 𝔥).comap
    ((R.cartanSubgroup 𝔥).subtype.comp ((MonoidHom.fst _ _).comp (R.rhoCover 𝔥 Φ).subtype))

open Classical in
/-- The relation `η_I(x_I) = η(x) ζ(x₀,x_I)⁻¹ κ(h)` for `x₀ = (h,z₀)` and `x_I = (h,z_I)`.
Here `x` is `rhoCoverTransfer` applied to `x₀`, `ζ = z₀ / (z_I |ξ_{2ρ_Σ}(h)|^{1/2})`
for `Σ = Φ₀ \ Φ_I`, and `κ` is the product of the signs of the real root characters in
`Φ \ Φ₀`. This incorporates the phase and the change of positive system of the
invariant integral. -/
def IsImaginaryCoverTransfer (Φ Φ₀ ΦI : Finset (𝔥 →ₗ[ℝ] ℂ))
    (η : R.rhoCover 𝔥 Φ →* ℂˣ) (ηI : R.rhoCover 𝔥 ΦI →* ℂˣ) : Prop :=
  ∀ (x : R.rhoCover 𝔥 Φ) (x₀ : R.rhoCover 𝔥 Φ₀) (xI : R.rhoCover 𝔥 ΦI),
    (x : R.cartanSubgroup 𝔥 × ℂˣ) = R.rhoCoverTransfer 𝔥 Φ₀ Φ x₀ →
    (x₀ : R.cartanSubgroup 𝔥 × ℂˣ).1 = (xI : R.cartanSubgroup 𝔥 × ℂˣ).1 →
    let h := (xI : R.cartanSubgroup 𝔥 × ℂˣ).1
    let ζ : ℂ := (x₀.val.2 : ℂ) /
      ((xI.val.2 : ℂ) * (Real.sqrt ‖(R.rhoSquareCharacter 𝔥 (Φ₀ \ ΦI) h : ℂ)‖ : ℂ))
    let κ : ℂ := ∏ α ∈ (Φ \ Φ₀).filter (R.IsRealCartanRoot 𝔥),
      (((SignType.sign (R.cartanRootCharacter 𝔥 α h : ℂ).re : SignType) : ℝ) : ℂ)
    (ηI xI : ℂ) = (η x : ℂ) * ζ⁻¹ * κ

/-- An element of the real Weyl group fixes `η` and has imaginary signature `−1`.
Taking `Φ` to consist of the positive imaginary roots puts both the signature and the
Weyl translates on the imaginary-root cover. -/
def HasNegativeImaginaryStabilizer (Φ : Finset (𝔥 →ₗ[ℝ] ℂ))
    (η : R.rhoCover 𝔥 Φ →* ℂˣ) : Prop :=
  ∃ (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (Φ' : Finset (𝔥 →ₗ[ℝ] ℂ)),
    R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) Φ Φ' ∧
    R.imaginarySignature 𝔥 Φ Φ' = -1 ∧
    ∀ x, (η x : ℂ) =
      R.rhoCoverWeylTranslate 𝔥 (n : R.zeroGroup) Φ Φ' (fun y => (η y : ℂ)) x

end RealReductiveGroup

/-- The regular character `Θδ` of the inducing representation has a nonzero coefficient at
`η|_{T̃_I}` in its compact Cartan numerator. The compact Cartan of `M` is identified over `G`
with `T`, the positive roots are restrictions of `Φ_I`, and the cover identification
preserves the second coordinate. The coefficient is expressed by `IsRhoCoverCoefficient`. -/
def ParabolicPair.HasCompactCartanCoefficient {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (ΦI : Finset (𝔥 →ₗ[ℝ] ℂ))
    (Θδ : P.zeroLevi.zeroGroup → ℂ) (η : R.rhoCover 𝔥 ΦI →* ℂˣ) : Prop :=
  ∃ (𝔟 : LieSubalgebra ℝ P.zeroLevi.lieAlgebra) (Ψ : Finset (𝔟 →ₗ[ℝ] ℂ))
    (e : P.zeroLevi.rhoCover 𝔟 Ψ ≃ₜ* R.rhoCoverCompactPart 𝔥 ΦI) (c : ℂ),
    P.zeroLevi.IsEllipticCartan 𝔟 ∧ P.zeroLevi.IsCartanPositiveSystem 𝔟 Ψ ∧
    (∀ X : 𝔟, ∃ Y : 𝔥, ((X : P.zeroLevi.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸)) ∧
    (∀ β, β ∈ Ψ ↔ ∃ α ∈ ΦI, ∀ (X : 𝔟) (Y : 𝔥),
      ((X : P.zeroLevi.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) → β X = α Y) ∧
    (∀ x : P.zeroLevi.rhoCover 𝔟 Ψ,
      let xM : P.zeroLevi.cartanSubgroup 𝔟 × ℂˣ := x
      let xG : R.cartanSubgroup 𝔥 × ℂˣ := (e x : R.rhoCover 𝔥 ΦI)
      (((xM.1 : P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) = ((xG.1 : R.zeroGroup) : G) ∧
        xM.2 = xG.2) ∧
    c ≠ 0 ∧ P.zeroLevi.IsRhoCoverCoefficient 𝔟 Ψ Θδ
      (η.comp ((R.rhoCoverCompactPart 𝔥 ΦI).subtype.comp e.toMulEquiv.toMonoidHom)) c

open Classical in
/-- **Fourier coefficients of the extended invariant integral** (Shelstad 1979, Lemma 5.3,
printed pp. 40–41, in the stable case, and the ordinary form in Bouaziz 1994,
Corollary 3.3.2 (c), printed p. 582). Let `R` have connected real points and let `χ` be a
continuous split character. Then:

* (a) For `f ∈ 𝒞(⁰G)` and an irreducible tempered representation with split character `χ⁻¹`
  and regular character `Θ`, `f Θ` is integrable.
* (b) At a θ-stable Cartan subgroup, assume that the higher split-rank orbital integrals of
  `f ∈ 𝒞(⁰G)` vanish. Its smooth extension `F` of the invariant integral is integrable.
  The coefficient `∫ F η⁻¹` is zero for an even unitary character `η`. For genuine `η`, the
  transferred character `η_I` gives the same vanishing if its stabilizer has negative
  imaginary signature. Otherwise `∫ F η⁻¹ = Σ_i c_i ∫ f Θ_i` with one finite family for all
  such `f`. The `Θ_i` are regular characters of the irreducible tempered summands of basic
  induction from the attached parabolic. The compact numerator of the inducing regular
  character has a nonzero coefficient at `η_I⁻¹|_{T̃_I}`, and the exponent has the differential
  of `η_I⁻¹` on `𝔞 ∩ ⁰𝔤`. The split centre acts by `χ⁻¹`.
-/
def CartanFourierCoefficientStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (χ : R.splitComponent →* ℂˣ), Continuous χ →
    (∀ (τ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
      τ.IsIrreducible → IsTempered R τ μ → HasSplitCharacter R τ χ⁻¹ →
      IsRegularCharacterFunction (R := R) τ χ μ Θ →
      ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f → Integrable (fun g => f g * Θ g) μ) ∧
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
    ∀ Φ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 Φ →
    ∀ (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
      (νH : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH νH →
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μCover : Measure (R.rhoCover 𝔥 Φ)) [μCover.IsHaarMeasure],
    let eligible := fun (f : R.zeroGroup → ℂ) (F : R.rhoCover 𝔥 Φ → ℂ) =>
      R.schwartzSpace d f ∧
      (∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥' →
        R.splitRank 𝔥 < R.splitRank 𝔥' →
        ∀ (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure] [IsMulRightInvariant μH']
          (νH' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
          IsCompatible (R.cartanSubgroup 𝔥') μ μH' νH' →
          ∀ h : R.cartanSubgroup 𝔥', R.weylDiscriminant ((h : R.zeroGroup) : G) ≠ 0 →
            cartanOrbitalIntegral 𝔥' νH' (h : R.zeroGroup) f = 0) ∧
      R.IsRhoCoverSmoothOn 𝔥 Φ Set.univ F ∧
      (∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ νH f x)
    (∀ f F, eligible f F → Integrable F μCover) ∧
    ∀ η : R.rhoCover 𝔥 Φ →* ℂˣ, Continuous η → (∀ x, ‖(η x : ℂ)‖ = 1) →
    let coeff := fun F : R.rhoCover 𝔥 Φ → ℂ => ∫ x, F x * (↑((η x)⁻¹) : ℂ) ∂μCover
    let ΦI := Φ.filter (R.IsImaginaryCartanRoot 𝔥)
    (¬ R.IsGenuineRhoCoverCharacter 𝔥 Φ η → ∀ f F, eligible f F → coeff F = 0) ∧
    (R.IsGenuineRhoCoverCharacter 𝔥 Φ η →
      ∃ (P : ParabolicPair R) (Φ₀ : Finset (𝔥 →ₗ[ℝ] ℂ)) (ηI : R.rhoCover 𝔥 ΦI →* ℂˣ),
        P.IsCuspidal ∧
        (∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.splitPart ↔ X ∈ 𝔥 ∧ X ∈ R.pSpace) ∧
        R.IsCartanPositiveSystem 𝔥 Φ₀ ∧ Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI ∧
        (∃ X : 𝔥, ((X : R.lieAlgebra) : 𝔸) = P.regular ∧
          ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re) ∧
        R.IsGenuineRhoCoverCharacter 𝔥 ΦI ηI ∧ (∀ x, ‖(ηI x : ℂ)‖ = 1) ∧
        R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ ΦI η ηI ∧
        (R.HasNegativeImaginaryStabilizer 𝔥 ΦI ηI →
          ∀ f F, eligible f F → coeff F = 0) ∧
        (¬ R.HasNegativeImaginaryStabilizer 𝔥 ΦI ηI →
          ∃ (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
            (μM : Measure P.zeroLevi.zeroGroup) (χM : P.zeroLevi.splitComponent →* ℂˣ)
            (Θδ : P.zeroLevi.zeroGroup → ℂ),
            P.IsBasicData δ ν ∧ μM.IsHaarMeasure ∧ Continuous χM ∧
            HasSplitCharacter P.zeroLevi δ χM⁻¹ ∧
            IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θδ ∧
            P.HasCompactCartanCoefficient 𝔥 ΦI Θδ ηI⁻¹ ∧
            (∃ lam : 𝔥 →ₗ[ℝ] ℂ, R.IsRhoCoverDifferential 𝔥 ΦI ηI⁻¹ lam ∧
              ∀ (X : 𝔥) (Y : P.splitPart), ((X : R.lieAlgebra) : 𝔸) = (Y : 𝔸) →
                (Y : 𝔸) ∈ R.zeroGroupLieAlgebra → ν Y = lam X) ∧
            let π := P.normalizedInduction δ ν
            HasSplitCharacter R π χ⁻¹ ∧
            ∃ (n : ℕ) (τ : Fin n → HilbertRepresentation.{v, max v w} G)
              (e : ∀ i, (τ i).Space →ₗᵢ[ℂ] π.Space) (Θ : Fin n → R.zeroGroup → ℂ) (c : Fin n → ℂ),
              (∀ i g x, e i ((τ i).action g x) = π.action g (e i x)) ∧
              (∀ i j, i ≠ j → ∀ x y, ⟪e i x, e j y⟫_ℂ = 0) ∧
              (⨆ i, LinearMap.range (e i).toLinearMap) = ⊤ ∧
              (∀ i, (τ i).IsIrreducible ∧ IsTempered R (τ i) μ ∧ HasSplitCharacter R (τ i) χ⁻¹ ∧
                IsRegularCharacterFunction (R := R) (τ i) χ μ (Θ i)) ∧
              ∀ f F, eligible f F → coeff F = ∑ i, c i * (∫ g, f g * Θ i g ∂μ)))

end Langlands.RealReductive
