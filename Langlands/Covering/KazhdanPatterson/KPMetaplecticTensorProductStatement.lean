import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Existence and uniqueness of the metaplectic tensor product for Kazhdan–Patterson covers -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- The metaplectic tensor product of Mezo and of Kaplan, Lapid and Zou, for the
Kazhdan–Patterson covers of `GL_r` and of its blocks, given by the Steinberg pushouts along the
inverse of the `n`-th Hilbert symbol (in either normalization) with the determinant twist by the
parameter `c`. For irreducible genuine smooth representations `π i` of the block covers and a
character `ω` of the centre of the cover of `GL_r`, a genuine smooth representation of the
covered Levi satisfying `IsGenuineMetaplecticTensorProduct` exists exactly when `ω` is compatible
with the tensor product of the restrictions of the `π i` to the determinant-power subgroups, and
any two such representations are isomorphic. -/
def KPMetaplecticTensorProductStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ρ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
      (hcᵢ : ∀ i, (typeASteinbergProjection (B.size i) F).ker ≤
        Subgroup.center (TypeASteinbergGroup (B.size i) F))
      (ρᵢ : ∀ i, (typeASteinbergProjection (B.size i) F).ker →* rootsOfUnity n F),
    (∀ α x y, ρ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    (∀ i α x y, ρᵢ i (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let σ := steinbergKPCocycle hc ρ n hn hA H c
    let κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F) :=
      fun i => steinbergKPCocycle (hcᵢ i) (ρᵢ i) n hn hA H 0
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
        (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (D : LocalSplitData (projection σ))
      (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (π : ∀ i : Fin B.length,
        letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
        GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B κ H c i)) ε),
      (∀ i : Fin B.length,
        letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
        (π i).obj.IsIrreducible) →
      ∀ ω : Subgroup.center σ.Extension →* ℂˣ,
        letI : TopologicalSpace σ.Extension := D.topology
        ((∃ τ : GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε,
            IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω τ) ↔
          CentralCharacterCompatible (coveredLeviAmbientCenter B σ)
            (coveredLeviPowerSubgroup B n σ) (coveredLeviCenterCharacter B σ ω)
            (coveredLeviBlockPowerTensor B n σ hn D ε κ H c m hA Dᵢ hB π).obj.representation) ∧
        ∀ τ τ' : GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε,
          IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω τ →
          IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω τ' →
          Nonempty (τ ≅ τ')

end Langlands.KazhdanPatterson
