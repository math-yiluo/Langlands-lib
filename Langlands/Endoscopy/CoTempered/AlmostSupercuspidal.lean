import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Classification.Supercuspidal
import Langlands.Topology.LocallyProfiniteProof

/-! # The almost supercuspidal condition of AGIKMS Definition 7.2.1 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.General

universe u g r

/-- Levi coordinates and radical for a maximal proper parabolic of a classical group. -/
structure ClassicalLevi (E : Type u) [Field E] [TopologicalSpace E]
    {G : Type g} [Group G] [TopologicalSpace G] (P : Subgroup G) where
  M : Subgroup G
  U : Subgroup G
  decomp : IsSemidirectDecomposition P M U
  closed : IsClosed (U : Set G)
  k : ℕ
  pos : 0 < k
  H : Type g
  [grp : Group H]
  [top : TopologicalSpace H]
  equiv : M ≃ₜ* (GeneralLinear k E × H)

attribute [instance] ClassicalLevi.grp ClassicalLevi.top

/-- A supplied parabolic system on the group of points. Each maximal proper parabolic
has its own choice of Levi and identification with a product. -/
structure ClassicalParabolics (E : Type u) [Field E] [TopologicalSpace E]
    (G : Type g) [Group G] [TopologicalSpace G] where
  parabolic : Set (Subgroup G)
  levi : ∀ P, Maximal (fun Q => Q ∈ parabolic ∧ Q ≠ ⊤) P → ClassicalLevi E P

variable {E : Type u} [Field E] [TopologicalSpace E]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Occurrence of an irreducible external tensor as a quotient of a subrepresentation
of the normalized Jacquet module. -/
def ClassicalLevi.Occurs {P : Subgroup G} (L : ClassicalLevi E P)
    (π : SmoothRep.{0,g,r} ℂ G) (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear L.k E))
    (σ : SmoothRep.{0,g,r} ℂ L.H) : Prop :=
  letI : NonarchimedeanGroup G := {
    is_nonarchimedean := by
      intro U hU
      obtain ⟨K, _, hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
        Topology.isLocallyProfinite_of_mathlib).2 U hU
      exact ⟨K, hK⟩ }
  let J := (normalizedJacquetFunctor L.U L.M L.closed L.decomp.levi_le_normalizer).obj π
  let τ : Representation ℂ L.M _ := (Representation.tprod (ρ.representation.comp (MonoidHom.fst _ L.H))
    (σ.representation.comp (MonoidHom.snd (GeneralLinear L.k E) _))).comp L.equiv.toMonoidHom
  τ.IsIrreducible ∧ ∃ S : Subrepresentation J.representation,
    ∃ f : S.toRepresentation.IntertwiningMap τ, Function.Surjective f

/-- Definition 7.2.1 relative to the supplied system of all parabolics. -/
def IsAlmostSupercuspidal (C : ClassicalParabolics E G) (π : SmoothRep.{0,g,r} ℂ G) : Prop :=
  π.IsIrreducible ∧ ∀ P (h : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
    let L := C.levi P h
    ∀ (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear L.k E)) (σ : SmoothRep.{0,g,r} ℂ L.H),
      ρ.IsIrreducible → GeneralLinear.IsSupercuspidal ρ.representation →
      L.Occurs π ρ σ → IsUnitarizable ρ.representation

end Langlands.Endoscopy.CoTempered
