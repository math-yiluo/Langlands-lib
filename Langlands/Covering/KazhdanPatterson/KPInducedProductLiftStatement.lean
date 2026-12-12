import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPInducedProduct
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.AllFieldBZ.Representation.Induction.BlockFactors

/-! # Lifting is compatible with products along block shapes -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Proposition 3.4 together with
Proposition 3.10 (1), for a block shape `B = (r₁, …, r_k)` of `r` and the full group `GL_r(F)`,
over a nonarchimedean local field `F` of characteristic zero containing `n` distinct `n`-th roots
of unity, for the Kazhdan–Patterson covers `G̃_s` of `GL_s(F)` with cover parameter `c`.
Let `π̃ᵢ` be genuine representations of `G̃_{rᵢ}` lifting to representations `ρᵢ` of `GL_{rᵢ}(F)`
(`IsKPCharacterLift`, which includes the irreducibility of both). Let `P` be a product
`(π̃₁ × ⋯ × π̃_k)_ω̃` (`IsKPInducedProduct`) for a character `ω̃` of the centre of `G̃_r`, and let
`π` be isomorphic to the normalized product `ρ₁ × ⋯ × ρ_k`. If `P` and `π` are irreducible, then
`P` lifts to `π`. -/
def KPInducedProductLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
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
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
      LocalFieldData.ofInstances F
    ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
      (πt : ∀ i : Fin B.length,
        KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
      (V : Fin B.length → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
      (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (P : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε)
      (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      (∀ i, letI := (D (B.size i)).topology
        IsKPCharacterLift hn (K (B.size i)) H c (D (B.size i)) ε
          (πt i).obj.representation (ρ i)) →
      IsKPInducedProduct hn hA K H c D ε B hB πt ω P →
      Nonempty (π.Equiv (T.normalizedProductInduced B ρ)) →
      letI := (D r).topology
      P.obj.IsIrreducible → π.IsIrreducible →
      IsKPCharacterLift hn (K r) H c (D r) ε P.obj.representation π

end Langlands.KazhdanPatterson
