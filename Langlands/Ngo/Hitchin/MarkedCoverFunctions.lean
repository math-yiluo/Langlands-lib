import Langlands.AlgebraicGeometry.Modules.FieldGlobalFunctionsAlgebra
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! # Global functions detected by the fibre of a proper cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules

namespace Langlands.Ngo.Hitchin
namespace MarkedCover

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

private lemma clopen (p : Y ⟶ Spec (CommRingCat.of k)) [IsProper p] (f : Γ(Y, ⊤)) :
    IsClopen (Y.basicOpen f : Set Y) := by
  let := GlobalFunctionsAlgebra.algebra p
  have := FieldGlobalFunctions.finite_algebra p
  have : IsArtinianRing Γ(Y, ⊤) := isArtinian_of_tower k inferInstance
  rw [← Scheme.toSpecΓ_preimage_basicOpen]
  exact (isClopen_discrete (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum Γ(Y, ⊤)))).preimage
    Y.toSpecΓ.continuous

variable (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ X) (z : Z ⟶ X)

include p in
/-- Every nonempty marking detects global functions on a reduced proper
flat cover of a connected proper scheme over a field. -/
theorem injective [IsProper p] [ConnectedSpace X] [IsProper q] [Flat q]
    [IsReduced Y] [Nonempty Z] :
    Function.Injective (pullback.fst q z).appTop := by
  intro a b h
  let f := a - b
  have hf : (pullback.fst q z).appTop f = 0 := by rw [show f = a - b from rfl, map_sub, h, sub_self]
  have hz : (pullback.fst q z) ⁻¹ᵁ Y.basicOpen f = ⊥ := by
    rw [Scheme.preimage_basicOpen_top, hf, Scheme.basicOpen_zero]
  have hc := clopen (q ≫ p) f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hi : IsClopen (q '' (Y.basicOpen f : Set Y)) :=
    ⟨q.isClosedMap _ hc.isClosed, q.isOpenMap _ hc.isOpen⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_basicOpen_eq_bot f
  apply bot_unique
  intro y hy
  obtain ⟨t⟩ := ‹Nonempty Z›
  have ht : z t ∈ q '' (Y.basicOpen f : Set Y) := by
    rw [hi.eq_univ ⟨_, y, hy, rfl⟩]
    exact Set.mem_univ _
  obtain ⟨w, hw, he⟩ := ht
  obtain ⟨v, hv, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := z) w t he
  have hv' : v ∈ (pullback.fst q z) ⁻¹ᵁ Y.basicOpen f := by
    change (pullback.fst q z) v ∈ Y.basicOpen f
    rw [hv]
    exact hw
  rw [hz] at hv'
  exact hv'.elim

/-- View a function on the cover as a function on the marked fibre. -/
def embedding [IsProper p] [ConnectedSpace X] [IsProper q] [Flat q]
    [IsReduced Y] [Nonempty Z] : Γ(Y, ⊤) ↪ Γ(pullback q z, ⊤) :=
  ⟨(pullback.fst q z).appTop, injective p q z⟩

end MarkedCover
end Langlands.Ngo.Hitchin
