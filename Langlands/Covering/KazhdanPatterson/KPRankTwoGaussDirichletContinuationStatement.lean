import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletConvergenceStatement

/-! # Meromorphic continuation of the rank-two Gauss sum series -/

noncomputable section

set_option autoImplicit false

open Langlands.Global
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The inverse absolute-value power on the local groups in §II.3. -/
def kpGaussLocalNormTwist (a : KPGaussLocalPowerGroup K S n) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log (kpGaussLocalAbsoluteValue a) : ℂ))

variable [NeZero n]

/-- Evaluate the normalized series `kpGaussDirichletSeries` along a complex norm twist of `φ`.
    Pullback by the local `n`-th power maps replaces `χ` by `χ |·|^(-n s)`, so the finite
    factor `L_f(1 - n, χ⁻¹)` becomes `L_f(1 - n + n s, χ⁻¹)`. -/
def kpGaussDirichletSeriesNormTwist (hζ : (primitiveRoots n K).Nonempty)
    (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : R[K, S]) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X)
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) (s : ℂ) : ℂ :=
  (∑' c : KPGaussModulusClass K S n,
      kpGaussDirichletTerm hζ ε ψ X φ T c *
        kpGaussLocalNormTwist (kpGaussLocalPowerDiagonal ⟨c.out.val, c.out.property.2⟩) s) *
    kpGaussFiniteHeckeLFunction χ.val⁻¹ (1 - (n : ℂ) + (n : ℂ) * s)

/-- The continuation on p. 134, following Theorem II.3.3, on each complex
    norm line with possible simple pole at the distinguished norm character. -/
def KPRankTwoGaussDirichletContinuationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (S : Finset (FinitePlace K)) [IsPrincipalIdealRing R[K, S]],
    (∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) →
    ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    ∀ (ψ : AddChar (Adeles K) Circle), IsKPRankTwoGaussAdditiveCharacter ψ S →
    ∀ (X : R[K, S]), X ≠ 0 →
    ∀ (φ : KPGaussSeriesCharacter K S n) (σ : ℝ), φ.HasAbsoluteExponent σ →
    ∀ (T : KPGaussRepresentativeFamily ψ S n X)
      (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}),
      ∃ F : ℂ → ℂ, MeromorphicNFOn F Set.univ ∧
        (∀ s, (3 : ℝ) / 2 < σ + s.re → F s = kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ s) ∧
        ∀ s, 1 < σ + s.re →
          (-1 : WithTop ℤ) ≤ meromorphicOrderAt F s ∧
          (meromorphicOrderAt F s < 0 →
            ∀ a : KPGaussLocalPowerGroup K S n,
              (φ.localCharacter a : ℂ) * kpGaussLocalNormTwist a s =
                kpGaussLocalNormTwist a (1 + 1 / (n : ℂ)))

end Langlands.KazhdanPatterson
