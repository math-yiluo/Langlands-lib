import Langlands.Representation.RealReductive.CompactEquivariantSectionProof
import Langlands.Representation.RealReductive.HarishChandraHilbertIrreducibility
import Langlands.Representation.RealReductive.HarishChandraQuotientStatement

/-! # Proof of exactness for a Hilbert quotient -/

namespace Langlands.RealReductive

open Langlands.Archimedean

set_option autoImplicit false

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

theorem harishChandraQuotient : HarishChandraQuotientStatement.{u, v, w, w'} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R V Q hadm p s hs hp
  obtain ⟨t, ht, hEquiv, hAdmissible⟩ :=
    compactEquivariantSection V Q R.maximalCompact R.maximalCompactHaar p s hs
      (fun k x => hp k x)
  let tK : Representation.IntertwiningMap
      (Q.toFrechet.linearRepresentation.comp R.maximalCompact.subtype)
      (V.toFrechet.linearRepresentation.comp R.maximalCompact.subtype) :=
    ⟨t, fun k => LinearMap.ext (hEquiv k)⟩
  let q := harishChandraMapOfIntertwiner (π := V.toFrechet) (σ := Q.toFrechet) R p hp
  refine ⟨hAdmissible hadm, q, fun _ => rfl, ?_,
    harishChandraMapOfIntertwiner_k (π := V.toFrechet) (σ := Q.toFrechet) R p hp,
    harishChandraMapOfIntertwiner_lie (π := V.toFrechet) (σ := Q.toFrechet) R p hp⟩
  intro y
  have hy : FiniteVectors.IsFiniteVector
      (Q.toFrechet.linearRepresentation.comp R.maximalCompact.subtype) y.val :=
    HarishChandraSpace.kFinite y.property
  have hx : t y.val ∈ harishChandraSpace R V.toFrechet := by
    rw [harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm]
    exact hy.map tK
  exact ⟨⟨t y.val, hx⟩, Subtype.ext (ht y.val)⟩

end Langlands.RealReductive
