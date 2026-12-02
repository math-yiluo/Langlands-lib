import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Irreducibility of products of two cuspidal genuine representations -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Proposition 6.10, for the Kazhdan–Patterson covers `G s` of
`GL_s(F)` with parameter `c`, given by the Steinberg pushouts along the inverse of the `n`-th
Hilbert symbol (in either normalization) with the determinant twist by `c`. The product
`(ρ₁ × ρ₂)_ω` is the normalized induction from the covered Levi of the two-block shape of a
representation `τ` satisfying `IsGenuineMetaplecticTensorProduct` for `ρ₁, ρ₂` and `ω`.
1. For irreducible quasicuspidal genuine `ρ₁, ρ₂` of covers of `GL_{r₁}(F)` and `GL_{r₂}(F)`
   with `r₁ ≠ r₂`, the product is irreducible.
2. For `r₁ = r₂`, the product is irreducible unless `ρ₁ ν ^ s` is weakly equivalent to `ρ₂` for
   some real `s`.
3. For an irreducible quasicuspidal genuine `ρ`, there is `s₀ > 0` such that, for every real
   `s`, the product `(ρ × ρ ν ^ s)_ω` is reducible exactly when `s = s₀` or `s = -s₀`. -/
def KPTwoCuspidalProductStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    -- (1) blocks of different sizes
    (∀ (r₁ r₂ : ℕ) (h₁ : 0 < r₁) (h₂ : 0 < r₂), r₁ ≠ r₂ →
      ∀ (ρ₁ : letI := (D r₁).topology; GenuineSmoothRep.{u, u, u} (inl (G r₁)) ε)
        (ρ₂ : letI := (D r₂).topology; GenuineSmoothRep.{u, u, u} (inl (G r₂)) ε),
      (letI := (D r₁).topology; ρ₁.obj.IsIrreducible) →
      (letI := (D r₂).topology; ρ₂.obj.IsIrreducible) →
      (letI := (D r₁).topology; IsKPQuasicuspidal (G r₁) (D r₁) hn ρ₁.obj.representation) →
      (letI := (D r₂).topology; IsKPQuasicuspidal (G r₂) (D r₂) hn ρ₂.obj.representation) →
      let B := Shahidi.twoBlocks r₁ r₂ h₁ h₂
      ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
          (G (r₁ + r₂)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
        (ω : Subgroup.center (G (r₁ + r₂)).Extension →* ℂˣ)
        (τ : letI := (D (r₁ + r₂)).topology;
          GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G (r₁ + r₂))) ε),
        IsGenuineMetaplecticTensorProduct B n (G (r₁ + r₂)) hn (D (r₁ + r₂)) ε
          (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
          (twoBlocksFamily (T := fun s => letI := (D s).topology;
            GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h₁ h₂ ρ₁ ρ₂) ω τ →
        letI := (D (r₁ + r₂)).topology;
        ((kpNormalizedInduction (G (r₁ + r₂)) (D (r₁ + r₂)) hn ε B).obj τ).obj.IsIrreducible) ∧
    -- (1) blocks of equal sizes
    (∀ (r : ℕ) (h : 0 < r)
        (ρ₁ ρ₂ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (G r)) ε),
      (letI := (D r).topology; ρ₁.obj.IsIrreducible) →
      (letI := (D r).topology; ρ₂.obj.IsIrreducible) →
      (letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ₁.obj.representation) →
      (letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ₂.obj.representation) →
      let B := Shahidi.twoBlocks r r h h
      ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
          (G (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
        (ω : Subgroup.center (G (r + r)).Extension →* ℂˣ)
        (τ : letI := (D (r + r)).topology;
          GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G (r + r))) ε),
        IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
          (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
          (twoBlocksFamily (T := fun s => letI := (D s).topology;
            GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ₁ ρ₂) ω τ →
        (letI := (D (r + r)).topology;
          ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ).obj.IsIrreducible) ∨
        ∃ s : ℝ, letI := (D r).topology;
          IsKPWeaklyEquivalent (inl (G r)) (projection (G r)) (D r).continuous_projection
            (projection_inl (G r)) n hn ε
            ((kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
              (projection_inl (G r)) ε s).obj ρ₁) ρ₂) ∧
    -- (2) the reducibility exponent
    (∀ (r : ℕ) (h : 0 < r)
        (ρ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (G r)) ε),
      (letI := (D r).topology; ρ.obj.IsIrreducible) →
      (letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation) →
      ∃ s₀ : ℝ, 0 < s₀ ∧
        let B := Shahidi.twoBlocks r r h h
        ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
            (G (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
          (s : ℝ) (ω : Subgroup.center (G (r + r)).Extension →* ℂˣ)
          (τ : letI := (D (r + r)).topology;
            GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G (r + r))) ε),
          IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
            (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
            (twoBlocksFamily (T := fun s => letI := (D s).topology;
              GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ
              (letI := (D r).topology;
                (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
                  (projection_inl (G r)) ε s).obj ρ)) ω τ →
          ((¬ letI := (D (r + r)).topology;
              ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ).obj.IsIrreducible) ↔
            s = s₀ ∨ s = -s₀))

end Langlands.KazhdanPatterson
