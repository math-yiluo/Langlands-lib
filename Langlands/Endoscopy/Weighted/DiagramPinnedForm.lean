import Langlands.Endoscopy.Weighted.DiagramLieParameter
import Langlands.GroupScheme.Reductive.StarActionQuasiSplitStatement

/-! # A quasi-split realization for a finite-stage based action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality Nonstandard

/-- Realize a prescribed action on a reduced based root datum as the star
action of a quasi-split group. The comparison on cocharacters is in the
covariant direction from the realized torus to the prescribed lattice. -/
def DiagramPinnedFormStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (A : BasedDatum.{0,0,0})
    (ρ : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* basedAutomorphisms A.datum A.base),
    (∃ L : IntermediateField F (SeparableClosure F), FiniteDimensional F L ∧
      ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, (∀ x ∈ L, σ x = x) → ρ σ = 1) →
    ∃ (h : DiagramPinned F (SeparableClosure F))
      (e : RootPairing.Equiv h.datum.datum A.datum), IsQuasiSplit h.group ∧
      (∀ i, i ∈ h.datum.simple ↔ e.indexEquiv i ∈ A.simple) ∧
      ∀ σ y, e.coweightEquiv.symm ((pinningStar h.pin σ).val.coweightEquiv.symm y) =
        (ρ σ).val.coweightEquiv.symm (e.coweightEquiv.symm y)

end Langlands.Endoscopy.Weighted
