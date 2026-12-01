import Langlands.MathlibBase
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.LocalSystems

/-!
# Equivariance on fibres for a group with transitive connected fibres

Let `F` be a fibre functor on a Galois category and `G` a group acting naturally on the fibres of
`F`. Let `ρ : H →* G` be a group homomorphism such that `H` acts transitively, through `ρ`, on the
fibre of every connected object. Then:

* `exists_smul_eq_of_isPretransitive_connected`: every `g ∈ G` agrees with some `ρ h` at any
  given point of any fibre;
* `map_smul_of_map_smul_comp`: a map of fibres commuting with `ρ(H)` commutes with `G`.

SGA 1, Exposé V, Proposition 6.9 states, without proof, that for an exact functor between Galois
categories compatible with fibre functors, surjectivity of the induced homomorphism of
fundamental groups, preservation of connected objects, and full faithfulness are equivalent.
The second lemma proves directly, without topology, the equivariance implication relevant to the
passage from preservation of connected objects to full faithfulness, by applying the first lemma
to the point `(x, φ x)` of the fibre of `X ⨯ Y`.
-/

noncomputable section

namespace CategoryTheory.PreGaloisCategory

open Limits

universe u₁ u₂ w

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F] {G : Type*} [Group G] [∀ X, MulAction G (F.obj X)] [IsNaturalSMul F G]
  {H : Type*} [Group H] (ρ : H →* G)

/-- If `H` acts transitively through `ρ` on the fibres of connected objects, every `g ∈ G` agrees
with an element of `ρ(H)` at any point of any fibre. -/
lemma exists_smul_eq_of_isPretransitive_connected
    (hρ : ∀ (X : C), IsConnected X → ∀ x y : F.obj X, ∃ h : H, ρ h • x = y)
    (g : G) {X : C} (x : F.obj X) : ∃ h : H, ρ h • x = g • x := by
  obtain ⟨Y, i, y, rfl, hY, -⟩ := fiber_in_connected_component F X x
  obtain ⟨h, hh⟩ := hρ Y hY y (g • y)
  exact ⟨h, by rw [← IsNaturalSMul.naturality, hh, IsNaturalSMul.naturality]⟩

/-- If `H` acts transitively through `ρ` on the fibres of connected objects, a map of fibres that
commutes with the action of `ρ(H)` commutes with the action of `G`. -/
lemma map_smul_of_map_smul_comp
    (hρ : ∀ (X : C), IsConnected X → ∀ x y : F.obj X, ∃ h : H, ρ h • x = y)
    {X Y : C} (φ : F.obj X → F.obj Y) (hφ : ∀ (h : H) x, φ (ρ h • x) = ρ h • φ x)
    (g : G) (x : F.obj X) : φ (g • x) = g • φ x := by
  let E := F ⋙ FintypeCat.incl
  let z : F.obj (X ⨯ Y) := (E.prodEquiv X Y).symm (x, φ x)
  have h₁ : F.map prod.fst z = x := Functor.map_fst_prodEquiv_symm (H := E) x (φ x)
  have h₂ : F.map prod.snd z = φ x := Functor.map_snd_prodEquiv_symm (H := E) x (φ x)
  obtain ⟨h, hh⟩ := exists_smul_eq_of_isPretransitive_connected F ρ hρ g z
  have k₁ : ρ h • x = g • x := by
    rw [← h₁, ← IsNaturalSMul.naturality, hh, IsNaturalSMul.naturality]
  have k₂ : ρ h • φ x = g • φ x := by
    rw [← h₂, ← IsNaturalSMul.naturality, hh, IsNaturalSMul.naturality]
  rw [← k₁, hφ, k₂]

end CategoryTheory.PreGaloisCategory
