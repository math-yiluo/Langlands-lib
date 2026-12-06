import Langlands.Covering.KazhdanPatterson.KPEisensteinRootTwist
import Langlands.Covering.KazhdanPatterson.KPFiniteSphericalFactor

/-! # The finite spherical Euler product for a KP root -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField IsDedekindDomain Langlands.Global ValuativeRel KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open LocalFactor.PadicAbelian (lFactor)

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The finite spherical root factor of a character `ψ` of the multiplicative
group of the Hilbert completion at `v`: the KP inverse Tate factor of the
absolute-value twist of `ψ` divided by the KP inverse Tate factor of `ψ`, both
taken at the transported uniformizer. For an unramified `ψ` this is the Euler
quotient `L(0, ψ) / L(1, ψ)`. -/
def kpFiniteSphericalRootFactor (v : Langlands.Global.FinitePlace K)
    (ψ : (HeightOneSpectrum.adicAbv K v).Completionˣ →* ℂˣ) : ℂ :=
  kpInverseTateFactor (kpFiniteUniformizer v)
      (kpAbsoluteValueCharacter (HeightOneSpectrum.adicAbv K v).Completion * ψ) /
    kpInverseTateFactor (kpFiniteUniformizer v) ψ

/-- In the Hilbert completion, the finite spherical root factor of a
transported finite Hecke component is the quotient of its Tate factors at zero
and one. -/
theorem kpFiniteSphericalRootFactor_heckeComponent (v : Langlands.Global.FinitePlace K)
    (χ : HeckeCharacter K) :
    kpFiniteSphericalRootFactor v (kpFiniteHeckeComponent v χ) =
      lFactor (CompletionPadic.topologicalData v) (χ.finiteComponent v) 0 /
        lFactor (CompletionPadic.topologicalData v) (χ.finiteComponent v) 1 := by
  unfold kpFiniteSphericalRootFactor
  rw [kpInverseTateFactor_absoluteValue_finiteCompletion]
  unfold kpFiniteHeckeComponent
  rw [kpInverseTateFactor_finiteCompletion]
  simp [div_eq_mul_inv, mul_comm]

namespace WeilHilbertSymbol

attribute [local instance] trivialCoefficientAction

variable {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K q)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K q)))
  (ρ : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K q)).ker →* rootsOfUnity n K)
  {J : ∀ q : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c hc ρ
local notation "η" => kpNumberFieldPlacePairing hζ
local notation "hdiag" => kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff

variable [∀ q, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel q :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q)))
  (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
    (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ)
  (ω : kpPowerCenterPreimage (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c →* ℂˣ)
  (hω : IsKPEisensteinCharacter (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c σ ε ω)

local notation "χ₀" =>
  kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω

/-- In the half-plane of absolute convergence, the continued partial Hecke
quotient is the product of the spherical root factors of the twisted inducing
character. The half-plane is independent of the excluded finite places. -/
theorem exists_hasProd_kpNumberFieldSphericalRootFactors {i j : Fin r} (hij : i ≠ j) :
    ∃ B : ℝ, ∀ (S : Finset (Langlands.Global.FinitePlace K)) (ν : Fin r → ℂ),
      B < (n * (ν i - ν j)).re →
      let R := kpPartialSphericalFactor (χ₀ hij) S (n * (ν i - ν j))
      HasProd (fun v : {v : Langlands.Global.FinitePlace K // v ∉ S} =>
        let ψ : (HeightOneSpectrum.adicAbv K v.1).Completionˣ →* ℂˣ :=
          kpRootPowerCharacter (Q (.inl v.1)) (η (.inl v.1)) c n
            (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) (hdiag (.inl v.1))
            (kpNumberFieldFiniteCenterCharacter hζ c hc ρ hJ s hs hcoeff
              (kpEisensteinTwist D₀ c ν ω) v.1) i j
        kpFiniteSphericalRootFactor v.1 ψ) R ∧ R ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_hasProd_kpPartialSphericalFactor (χ₀ hij)
  refine ⟨B, fun S ν hν => ?_⟩
  obtain ⟨hprod, hne⟩ := hB S (n * (ν i - ν j)) hν
  refine ⟨hprod.congr_fun (fun v => ?_), hne⟩
  have hroot := kpNumberFieldFiniteCenterCharacter_rootPower hζ c hc ρ hJ s hs hcoeff hOpen hπ
    σ hσ ε (kpEisensteinTwist D₀ c ν ω) (hω.twist D₀ c hOpen hπ hσ ν) hij v.1
  rw [kpAdelicPowerHeckeCharacter_twist c hζ hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω ν hij]
    at hroot
  exact (congrArg (kpFiniteSphericalRootFactor v.1) hroot).trans
    (kpFiniteSphericalRootFactor_heckeComponent v.1
      (χ₀ hij * HeckeCharacter.normPower K (n * (ν i - ν j))))

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
