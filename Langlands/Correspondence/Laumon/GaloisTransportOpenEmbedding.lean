import Langlands.Algebra.BrauerComparison.SeparableRestriction
import Langlands.Correspondence.Laumon.GaloisTransportTopology
import Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport

/-!
# Open embedding of the Galois group of a finite extension

Conjugation by an isomorphism of ambient fields is continuous for the Krull topologies. For a
finite extension, the inclusion after conjugation has open range. These facts apply to
`galoisTransportHom`, the inclusion of Galois groups used in finite-index induction.
-/

noncomputable section

namespace Langlands.Henniart.Laumon

universe u

open Ramification.Local

variable {KX KY ΩX ΩY : Type u} [Field KX] [Field KY] [Field ΩX] [Field ΩY]
  [Algebra KX KY] [Algebra KX ΩX] [Algebra KY ΩY]
  (τ : ΩY ≃+* ΩX)
  (hτ : ∀ a : KX, τ (algebraMap KY ΩY (algebraMap KX KY a)) = algebraMap KX ΩX a)

/-- Continuity of Galois transport follows from semilinear conjugation onto
`Gal(ΩX/τ(KY))` and restriction of scalars. -/
theorem continuous_galoisTransportHom [Algebra.IsAlgebraic KX ΩX] :
    Continuous (galoisTransportHom τ hτ) := by
  let L := galoisTransportField τ hτ
  let e : KY ≃+* L := (AlgEquiv.ofInjectiveField (galoisTransportAlgHom τ hτ)).toRingEquiv
  have he (b : KY) : τ (algebraMap KY ΩY b) = algebraMap L ΩX (e b) := rfl
  let C := semilinearAutCongr e τ he
  have hC : Continuous C :=
    continuous_of_semilinear e τ he C.toMonoidHom (fun σ x => by
      simp [C, semilinearAutCongr_apply])
  have : Algebra.IsAlgebraic L ΩX := Algebra.IsAlgebraic.tower_top (K := KX) L
  exact (BrauerComparison.krullRestrictScalars KX L ΩX).continuous.comp hC

/-- Galois transport from a finite extension is an open embedding when the source has
compact Krull topology, as it does for a Galois extension. -/
theorem isOpenEmbedding_galoisTransportHom [Algebra.IsAlgebraic KX ΩX] [IsGalois KY ΩY]
    [FiniteDimensional KX KY] : Topology.IsOpenEmbedding (galoisTransportHom τ hτ) := by
  have : T2Space (ΩX ≃ₐ[KX] ΩX) := krullTopology_t2
  have hemb := (continuous_galoisTransportHom τ hτ).isClosedEmbedding
    (galoisTransportHom_injective τ hτ)
  exact ⟨hemb.isEmbedding, isOpen_range_galoisTransportHom τ hτ⟩

end Langlands.Henniart.Laumon
