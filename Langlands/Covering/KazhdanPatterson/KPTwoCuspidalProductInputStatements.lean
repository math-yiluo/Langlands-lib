import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductStatement
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex

/-! # Inputs to the irreducibility criterion for two cuspidal genuine representations

Seven propositions about the Kazhdan–Patterson covers `G s` of `GL_s(F)` of
`KPTwoCuspidalProductStatement`, in the same setting and with the same products
`(ρ₁ × ρ₂)_ω`: the normalized induction from the covered Levi of a two-block shape of a
representation `τ` satisfying `IsGenuineMetaplecticTensorProduct`. They are the results of
Kaplan, Lapid and Zou (2023) and of Renard (VII.1.3) on which the proof of Proposition 6.10 of
Kaplan, Lapid and Zou rests. This file states them and does not prove them.
-/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

/-- Renard, VII.1.3, for the covered Levi of a two-block shape (Kaplan, Lapid and Zou, proof of
Proposition 6.10(1)): if the product `(ρ₁ × ρ₂)_ω` of irreducible quasicuspidal genuine
representations is reducible, then `r₁ = r₂`, and some `g` of the ambient cover outside the
covered Levi normalizes it and carries the representation `τ` of the covered Levi to a twist of
itself by a character `x ↦ ∏ᵢ |det xᵢ| ^ aᵢ` with real exponents `aᵢ`, where the `xᵢ` are the
diagonal blocks of the image of `x` in `GL_{r₁}(F) × GL_{r₂}(F)`. -/
def KPTwoBlockCuspidalReducibilityStatement : Prop :=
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r₁ r₂ : ℕ) (h₁ : 0 < r₁) (h₂ : 0 < r₂)
      (ρ₁ : letI := (D r₁).topology; GenuineSmoothRep.{u, u, u} (inl (G r₁)) ε)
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
      (¬ letI := (D (r₁ + r₂)).topology;
        ((kpNormalizedInduction (G (r₁ + r₂)) (D (r₁ + r₂)) hn ε B).obj τ).obj.IsIrreducible) →
      letI := (D (r₁ + r₂)).topology
      r₁ = r₂ ∧
        ∃ (g : (G (r₁ + r₂)).Extension)
          (hg : ∀ x ∈ leviPreimage B (G (r₁ + r₂)), g * x * g⁻¹ ∈ leviPreimage B (G (r₁ + r₂))),
          g ∉ leviPreimage B (G (r₁ + r₂)) ∧
          ∃ (a : Fin B.length → ℝ) (T : τ.obj ≃ₗ[ℂ] τ.obj),
            ∀ (x : leviPreimage B (G (r₁ + r₂))) (v : τ.obj),
              T (τ.obj.representation x v) =
                ((∏ i : Fin B.length, (LocalField.residueNormalizedAbsoluteValue F
                    (GeneralLinear.determinant
                      (coveredLeviBlockProjection B (G (r₁ + r₂)) x i) : F)) ^ a i : ℝ) : ℂ) •
                  τ.obj.representation ⟨g * x.1 * g⁻¹, hg x.1 x.2⟩ (T v)

/-- Kaplan, Lapid and Zou, Proposition 4.13, for two blocks of equal size `r`: if `τ` is a
metaplectic tensor product of `π₁, π₂` with respect to `ω`, and `g` in the cover of
`GL_{2r}(F)` normalizes the covered Levi without lying in it, then the conjugate `x ↦ τ(g x g⁻¹)`
is isomorphic to a metaplectic tensor product `τ'` of `π₂, π₁` with respect to the same `ω`. -/
def KPTwoBlockWeylConjugateStatement : Prop :=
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ) (h : 0 < r)
      (π₁ π₂ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (G r)) ε),
    (letI := (D r).topology; π₁.obj.IsIrreducible) →
    (letI := (D r).topology; π₂.obj.IsIrreducible) →
    let B := Shahidi.twoBlocks r r h h
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (ω : Subgroup.center (G (r + r)).Extension →* ℂˣ)
      (τ : letI := (D (r + r)).topology;
        GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G (r + r))) ε),
      IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
        (twoBlocksFamily (T := fun s => letI := (D s).topology;
          GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h π₁ π₂) ω τ →
      ∀ (g : (G (r + r)).Extension)
        (hg : ∀ x ∈ leviPreimage B (G (r + r)), g * x * g⁻¹ ∈ leviPreimage B (G (r + r))),
        g ∉ leviPreimage B (G (r + r)) →
        letI := (D (r + r)).topology
        ∃ (τ' : letI := (D (r + r)).topology;
            GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G (r + r))) ε)
          (T : τ.obj ≃ₗ[ℂ] τ'.obj),
          IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
            (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
            (twoBlocksFamily (T := fun s => letI := (D s).topology;
              GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h π₂ π₁) ω τ' ∧
          ∀ (x : leviPreimage B (G (r + r))) (v : τ.obj),
            T (τ.obj.representation ⟨g * x.1 * g⁻¹, hg x.1 x.2⟩ v) = τ'.obj.representation x (T v)

/-- Kaplan, Lapid and Zou, §4 (the metaplectic tensor product determines its factors up to weak
equivalence, Definition 4.2): if one genuine representation `τ` of the covered Levi of a block
shape `B` is a metaplectic tensor product both of irreducible `π i` and of irreducible `π' i`,
then `π i` and `π' i` are weakly equivalent for every block `i`. -/
def KPMetaplecticTensorProductFactorsStatement : Prop :=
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
      (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (π π' : ∀ i : Fin B.length, letI := (D (B.size i)).topology;
        GenuineSmoothRep.{u, u, u} (inl (G (B.size i))) ε),
    (∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) →
    (∀ i, letI := (D (B.size i)).topology; (π' i).obj.IsIrreducible) →
    ∀ (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
      (τ : letI := (D r).topology;
        GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G r)) ε),
      IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ →
      IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
        (fun i => K (B.size i)) H c m' hA (fun i => D (B.size i)) hB π' ω' τ →
      ∀ i : Fin B.length, letI := (D (B.size i)).topology;
        IsKPWeaklyEquivalent (inl (G (B.size i))) (projection (G (B.size i)))
          (D (B.size i)).continuous_projection (projection_inl (G (B.size i))) n hn ε
          (π i) (π' i)

/-- Kaplan, Lapid and Zou, Proposition 5.2(3) and (5), for two quasicuspidal blocks of equal
size: the products `(ρ₁ × ρ₂)_ω` and `(ρ₂ × ρ₁)_ω` have the same Jordan–Hölder factors, so one
is irreducible exactly when the other is. -/
def KPTwoBlockSwapIrreducibilityStatement : Prop :=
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ) (h : 0 < r)
      (ρ₁ ρ₂ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (G r)) ε),
    (letI := (D r).topology; ρ₁.obj.IsIrreducible) →
    (letI := (D r).topology; ρ₂.obj.IsIrreducible) →
    (letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ₁.obj.representation) →
    (letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ₂.obj.representation) →
    let B := Shahidi.twoBlocks r r h h
    ∀ (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (ω : Subgroup.center (G (r + r)).Extension →* ℂˣ)
      (τ τ' : letI := (D (r + r)).topology;
        GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G (r + r))) ε),
      IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
        (twoBlocksFamily (T := fun s => letI := (D s).topology;
          GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ₁ ρ₂) ω τ →
      IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
        (fun i => K (B.size i)) H c m' hA (fun i => D (B.size i)) Nat.zero_lt_two
        (twoBlocksFamily (T := fun s => letI := (D s).topology;
          GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ₂ ρ₁) ω τ' →
      ((letI := (D (r + r)).topology;
          ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ).obj.IsIrreducible) ↔
        (letI := (D (r + r)).topology;
          ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ').obj.IsIrreducible))

/-- Kaplan, Lapid and Zou, proof of Proposition 6.10(2), first step (from Theorem 6.2, with
Savin's Proposition 6.3 or Lapid–Mínguez, Lemma A.5): for an irreducible quasicuspidal genuine
`ρ`, every product `(ρ × ρ)_ω` is irreducible. -/
def KPCuspidalSquareIrreducibilityStatement : Prop :=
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ) (h : 0 < r)
      (ρ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (G r)) ε),
    (letI := (D r).topology; ρ.obj.IsIrreducible) →
    (letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation) →
    let B := Shahidi.twoBlocks r r h h
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (ω : Subgroup.center (G (r + r)).Extension →* ℂˣ)
      (τ : letI := (D (r + r)).topology;
        GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G (r + r))) ε),
      IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
        (twoBlocksFamily (T := fun s => letI := (D s).topology;
          GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ ρ) ω τ →
      letI := (D (r + r)).topology;
      ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ).obj.IsIrreducible

/-- Kaplan, Lapid and Zou, proof of Proposition 6.10(2), second step (from Theorem 6.2 and the
unitarizability argument of Zelevinsky, §1.11): for an irreducible quasicuspidal genuine `ρ`,
some product `(ρ × ρ ν ^ s)_ω` with `s > 0` is reducible. -/
def KPCuspidalReducibilityPointExistenceStatement : Prop :=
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ) (h : 0 < r)
      (ρ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (G r)) ε),
    (letI := (D r).topology; ρ.obj.IsIrreducible) →
    (letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation) →
    let B := Shahidi.twoBlocks r r h h
    ∃ s : ℝ, 0 < s ∧
      ∃ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
          (G (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
        (ω : Subgroup.center (G (r + r)).Extension →* ℂˣ)
        (τ : letI := (D (r + r)).topology;
          GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G (r + r))) ε),
        IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
          (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
          (twoBlocksFamily (T := fun s => letI := (D s).topology;
            GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ
            (letI := (D r).topology;
              (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
                (projection_inl (G r)) ε s).obj ρ)) ω τ ∧
        ¬ (letI := (D (r + r)).topology;
          ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ).obj.IsIrreducible)

/-- Kaplan, Lapid and Zou, §7.1, after Proposition 7.2 (following Lapid–Mínguez, Lemma A.3):
for an irreducible quasicuspidal genuine `ρ` there is at most one `s > 0` for which some product
`(ρ × ρ ν ^ s)_ω` is reducible. -/
def KPCuspidalReducibilityPointUniquenessStatement : Prop :=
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ) (h : 0 < r)
      (ρ : letI := (D r).topology; GenuineSmoothRep.{u, u, u} (inl (G r)) ε),
    (letI := (D r).topology; ρ.obj.IsIrreducible) →
    (letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation) →
    let B := Shahidi.twoBlocks r r h h
    ∀ (s s' : ℝ), 0 < s → 0 < s' →
    ∀ (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G (r + r)) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (ω ω' : Subgroup.center (G (r + r)).Extension →* ℂˣ)
      (τ τ' : letI := (D (r + r)).topology;
        GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G (r + r))) ε),
      IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
        (twoBlocksFamily (T := fun s => letI := (D s).topology;
          GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ
          (letI := (D r).topology;
            (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
              (projection_inl (G r)) ε s).obj ρ)) ω τ →
      IsGenuineMetaplecticTensorProduct B n (G (r + r)) hn (D (r + r)) ε
        (fun i => K (B.size i)) H c m' hA (fun i => D (B.size i)) Nat.zero_lt_two
        (twoBlocksFamily (T := fun s => letI := (D s).topology;
          GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h ρ
          (letI := (D r).topology;
            (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
              (projection_inl (G r)) ε s').obj ρ)) ω' τ' →
      (¬ letI := (D (r + r)).topology;
        ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ).obj.IsIrreducible) →
      (¬ letI := (D (r + r)).topology;
        ((kpNormalizedInduction (G (r + r)) (D (r + r)) hn ε B).obj τ').obj.IsIrreducible) →
      s = s'

end Langlands.KazhdanPatterson
