import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletConvergenceStatement

/-! # Enlarging the set of places in a rank-two Gauss sum series -/

noncomputable section

set_option autoImplicit false

open Langlands.GaloisCohomology (mem_unitsPow unitsPow unitsPow_le_unitsPowIn)
open Langlands.Global
open Langlands.Global.HeckeDivisor (principalDivisor)
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

private theorem pow_mem_kpGaussLocallyNthPowers (a : Kˣ) (S : Finset (FinitePlace K))
    (n : ℕ) : a ^ n ∈ kpGaussLocallyNthPowers S n := by
  have ha : a ^ n ∈ unitsPow K n := mem_unitsPow.mpr ⟨a, rfl⟩
  exact Subgroup.mem_inf.mpr
    ⟨Subgroup.mem_iInf.mpr fun _ => unitsPow_le_unitsPowIn _ _ _ ha,
      Subgroup.mem_iInf.mpr fun _ => unitsPow_le_unitsPowIn _ _ _ ha⟩

/-- The finite geometric sum on p. 133. The local quotient of order `q^k` has
    one unit for `k = 0` and `q^k - q^(k-1)` units for positive `k`. -/
def kpGaussPrimeReductionCoefficient (q n ℓ : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (ℓ / n + 1),
    (if j = 0 then 1 else (q ^ (n * j) - q ^ (n * j - 1) : ℕ) : ℂ) * z ^ j

/-- Kazhdan–Patterson, Proposition II.3.2, in the half-plane of absolute
    convergence. The characters before and after adjoining `v` have the same
    Hecke extension, with unramified component at `v`. -/
def KPRankTwoGaussPrimeReductionStatement : Prop := by
  classical
  exact ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (S : Finset (FinitePlace K)) [IsPrincipalIdealRing R[K, S]],
    (∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) →
    ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    ∀ (ψ : AddChar (Adeles K) Circle), IsKPRankTwoGaussAdditiveCharacter ψ S →
    ∀ (v : FinitePlace K), v ∉ S →
    ∀ (π : Kˣ) (hπ : (π : K) ∈ R[K, S]),
      (∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) →
      (∀ a : (v.adicCompletionIntegers K)ˣ,
        ∃ (u : kpGaussModulusUnits S n) (b : (v.adicCompletionIntegers K)ˣ),
          algebraMap K (FiniteCompletion K v) ((u.val : R[K, S]) : K) =
            (a.val : FiniteCompletion K v) * (b.val : FiniteCompletion K v) ^ n) →
      ∀ (X : R[K, S]) (hX : X ≠ 0),
        let S' := insert v S
        let ℓ := (principalDivisor (Units.mk0 (X : K) (fun h => hX (Subtype.ext h))) v).toNat
        let X₀ := (X : K) / (π : K) ^ ℓ
        ∀ (hπpow : π ^ (ℓ + 1) ∈ kpGaussLocallyNthPowers S n)
          (φ : KPGaussSeriesCharacter K S n) (φ' : KPGaussSeriesCharacter K S' n)
          (χ : HeckeCharacter K) (hχ : φ.IsHeckeExtension χ) (hχ' : φ'.IsHeckeExtension χ)
          (σ : ℝ),
          φ.HasAbsoluteExponent σ → (3 : ℝ) / 2 < σ →
          ∃ X₁ X₂ : R[K, S'],
            (X₁ : K) = (X : K) ∧ (X₂ : K) = X₀ * (π : K) ^ ((n : ℤ) - ℓ - 2) ∧
            ∀ (T : KPGaussRepresentativeFamily ψ S n X)
              (T₁ : KPGaussRepresentativeFamily ψ S' n X₁)
              (T₂ : KPGaussRepresentativeFamily ψ S' n X₂),
              let p : R[K, S] := ⟨π, hπ⟩
              ∀ (P : Finset R[K, S]), IsKPRestrictedGaussRepresentativeSet ψ S X₀ p P →
                let q := Ideal.absNorm v.asIdeal
                let z : ℂ := φ.onDiagonal ⟨π ^ n, pow_mem_kpGaussLocallyNthPowers π S n⟩
                let z' : ℂ := φ.onDiagonal ⟨π ^ (ℓ + 1), hπpow⟩
                kpGaussDirichletSeries hζ ε ψ X φ T ⟨χ, hχ⟩ =
                  kpGaussPrimeReductionCoefficient q n ℓ z *
                      kpGaussDirichletSeries hζ ε ψ X₁ φ' T₁ ⟨χ, hχ'⟩ +
                    kpRestrictedGaussSum hζ (ε ^ (ℓ + 1)) ψ S X₀ p
                        (fun hp => π.ne_zero (congrArg (fun x : R[K, S] => (x : K)) hp)) P *
                      (q : ℂ) ^ ℓ * z' * kpGaussDirichletSeries hζ ε ψ X₂ φ' T₂ ⟨χ, hχ'⟩

end Langlands.KazhdanPatterson
