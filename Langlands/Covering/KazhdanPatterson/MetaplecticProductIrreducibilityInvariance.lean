import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductTwist
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist

/-! # Irreducibility is independent of the realization of the covered product -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open CategoryTheory

attribute [local instance] trivialCoefficientAction

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (D : LocalSplitData (projection σ))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
  (hexp : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uF, uF, uV} (inl (twistedBlockCocycle B κ H c i)) ε)
  (hirr : ∀ i,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    (π i).obj.IsIrreducible)
  (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hκ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

local notation "IsProduct" => IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hexp Dᵢ hB π
local notation "I" => kpNormalizedInduction σ D hn ε B

set_option maxHeartbeats 1500000 in
include hirr hr hskew hrad hσ hκ in
/-- With uniqueness for a given ambient central character, the irreducibility of normalized
induction is the same for any two realizations of the block product. -/
theorem kpNormalizedInduction_isIrreducible_iff_of_tensor_products
    (ω ω' : Subgroup.center σ.Extension →* ℂˣ)
    (τ τ' : KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B)
    (hτ : IsProduct ω τ)
    (hτ' : IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m' hexp Dᵢ hB π ω' τ')
    (huniq : letI : TopologicalSpace σ.Extension := D.topology
      ∀ X Y : KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B,
        IsProduct ω' X → IsProduct ω' Y → Nonempty (X ≅ Y)) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((I).obj τ).obj.IsIrreducible ↔ ((I).obj τ').obj.IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  have hτ'₀ := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n σ hn D ε κ H c m m'
    hexp Dᵢ hB π ω' τ').mpr hτ'
  obtain ⟨χ, hω, hχ⟩ := exists_smoothCharacter_of_tensor_products B n σ hn D ε κ H c m
    hexp Dᵢ hB π hirr hr hskew hrad hσ hκ ω ω' τ τ' hτ hτ'₀
  let X := (coveredLeviDeterminantPowerTwist B n σ D ε χ hχ).obj τ
  have hX : IsProduct ω' X := IsGenuineMetaplecticTensorProduct.determinantPowerTwist B n σ D ε
    hn κ H c m hexp Dᵢ hB π ω ω' τ χ hχ hω hτ
  obtain ⟨e⟩ := huniq X τ' hX hτ'₀
  let iso := (genuineSmoothProperty (inl σ) ε).ι.mapIso ((I).mapIso e)
  have he : (((I).obj X).obj).IsIrreducible ↔ (((I).obj τ').obj).IsIrreducible :=
    ⟨SmoothRep.isIrreducible_of_iso iso, SmoothRep.isIrreducible_of_iso iso.symm⟩
  exact (kpNormalizedInduction_isIrreducible_of_twist_iff σ D hn B ε χ hχ τ X rfl).symm.trans he

end Langlands.KazhdanPatterson
