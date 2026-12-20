import Langlands.Endoscopy.Classical.SplitBCLeviProof
import Langlands.Representation.Whittaker.EntrywiseCharacter

noncomputable section

namespace Langlands.Endoscopy.Tempered

open GeneralLinear Whittaker SplitBC
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints

universe u g r

/-- The preimage of the maximal unipotent under the block embedding
and the restriction of its character, with a residual factor. -/
def IsBlockDatum {F : Type u} [Field F] {n : ℕ} (c : EvenOrthogonal.Cuts n)
    (ψ : AddChar F ℂ) {G : Type g} [Group G] (U : Subgroup G) (χ : U →* ℂˣ)
    {R : Type r} [Group R] (N : Subgroup R) (η : N →* ℂˣ)
    (e : c.Blocks F → R → G) : Prop :=
  (∀ a h, e a h ∈ U ↔ (∀ i, a i ∈ upperUnipotent (c.width i) F) ∧ h ∈ N) ∧
  ∀ (a : ∀ i, ↥(upperUnipotent (c.width i) F)) (h : N)
    (hu : e (fun i => (a i).val) h.val ∈ U),
    χ ⟨_, hu⟩ = (∏ i, entrywiseCharacter ψ (c.width i) (a i)) * η h

/-- Restrict the pinned datum of either split family along its concrete
Levi embedding. -/
def SplitBCWhittakerRestrictionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (ψ : AddChar F.Carrier ℂ),
    IsBlockDatum c ψ (unipotent b n F.Carrier) (whittaker b n ψ)
      (unipotent b (n - c.last) F.Carrier) (whittaker b (n - c.last) ψ)
      (fun a h => (LeviBlocks.leviEquiv c (a, h)).val)

end Langlands.Endoscopy.Tempered
