import Langlands.Stabilization.Local.Weighted.Expansions.Untwisting
import Langlands.Topology.LocallyProfinite
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Separation of a torus subgroup by powers in the ambient group -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- Projection to the original torus in the last fibre product of III.2.2. -/
def torusProjection {T D B : Type u} [CommGroup T] [CommGroup D] [CommGroup B]
    (i : T →* D) (g : B →* D) : torusPullback i g →* T :=
  (MonoidHom.fst T B).comp (torusPullback i g).subtype

/-- The separation and pullback steps in the non-archimedean proof of III.2.2. -/
def PowerSeparationStatement : Prop :=
  ∀ {T D : Type u} [CommGroup T] [CommGroup D] [TopologicalSpace T] [TopologicalSpace D]
    [IsTopologicalGroup T] [IsTopologicalGroup D] (i : T →* D) (U : OpenSubgroup T)
    [Finite (T ⧸ U.toSubgroup)], _root_.Topology.IsEmbedding i → Topology.IsLocallyProfinite D →
    (∃ s : Set D, IsCompact s ∧ Subgroup.closure s = ⊤) →
    ∃ N : ℕ, 0 < N ∧
      (∀ d : D, ∀ t : T, d ^ N = i t → t ∈ U) ∧
      ((powMonoidHom N).range ⊔ U.toSubgroup.map i).comap i = U.toSubgroup ∧
      ∀ {B : Type u} [CommGroup B] (g : B →* D),
        g.range = (powMonoidHom N).range ⊔ U.toSubgroup.map i →
        (torusProjection i g).range = U.toSubgroup

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.PowerSeparationStatement
