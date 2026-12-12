import Langlands.Covering.KazhdanPatterson.AmbientPowerLeviTopology
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.KTheory.HilbertNormResiduePairing

/-! # The corrected star map on a standard Levi subgroup -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open JacquetLanglands (IsRegularSemisimple)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Lemma 3.5, for the corrected
star map. If the `n`-th power of a block diagonal matrix is regular semisimple, its star
is the image of the tuple of block stars under the central product map for any comparison
of the block and ambient covers over the Levi embedding fixing the coefficients. -/
def KPStarBlockCompatibilityStatement : Prop :=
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
    ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length),
    let κ := fun i : Fin B.length => K (B.size i)
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) (G r)
        (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)) (z : B.Levi F),
      IsRegularSemisimple ((B.leviEmbedding F z) ^ n) →
      let y : ∀ i, powerFactorPreimage B n κ H c i := fun i =>
        ⟨kpTwistedStarMap hn (κ i) H c (z i), by
          change projection ((κ i).pointwiseMul (determinantTwist H c))
            (kpTwistedStarMap hn (κ i) H c (z i)) ∈ determinantPowerSubgroup n (B.size i) F
          rw [projection_kpTwistedStarMap, mem_determinantPowerSubgroup, map_pow]
          exact ⟨determinant (z i), rfl⟩⟩
      kpTwistedStarMap hn (K r) H c (B.leviEmbedding F z) =
        (coveredLeviPowerEquiv B n (G r)
          ((localAmbientPowerPresentation B n κ H c (G r) m hA hB).projection y)).val.val

end Langlands.KazhdanPatterson
