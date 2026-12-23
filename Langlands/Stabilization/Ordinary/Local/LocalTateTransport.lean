import Langlands.ClassFieldTheory.Local.ClassFormation
import Langlands.Cohomology.Tate.FreeTensorCupStatement

/-! # The local fundamental class under a change of Galois group -/

open CategoryTheory Langlands.Tate Langlands.ClassFieldTheory.Local

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- A local fundamental class gives a unique class in the common coordinates,
and its restrictions satisfy the subgroup hypotheses for Tate–Nakayama. -/
def LocalTateTransportStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (I : InvariantFamily.{u,u} p), I.RelativeClassFormation →
    ∀ (K : PadicField.{u} p) (L : Type u) [Field L] [Algebra K.Carrier L]
      [FiniteDimensional K.Carrier L] [IsGalois K.Carrier L]
      (G : Type u) [Group G] [Fintype G] (d : (L ≃ₐ[K.Carrier] L) →* G),
      Function.Bijective d →
      ∀ (M : Rep.{u} IntegralScalar.{u} G)
        (q : Rep.res d M ≅ unitsRepresentation K.Carrier L),
        (∃! a : groupCohomology M 2, IsFundamentalClass K.Carrier L (I.relative K L)
          (groupCohomology.map d q.hom 2 a)) ∧
        ∀ a : groupCohomology M 2, IsFundamentalClass K.Carrier L (I.relative K L)
          (groupCohomology.map d q.hom 2 a) → IsTateClass M a

end Langlands.Stabilization.Ordinary.Local
