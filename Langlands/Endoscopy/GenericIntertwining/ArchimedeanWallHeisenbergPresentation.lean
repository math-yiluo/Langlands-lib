import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergAngular
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactBlocks

/-! # Compatible real presentations at all multipliable unitary weights -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight OppositeRoot ClassicalAdjoint
open ArchimedeanClassical (component)
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean ArchimedeanFactors
open scoped Classical

variable {n : ℕ} {L : Levi .linear n} {β : Weight n}
  (ht : Twist.unitary.Fits L) (φ : ClassicalAdjoint.Parameter L .unitary component)
  (hφ : φ.Bounded)

theorem WeightChain.unique (c d : WeightChain L β) : c = d := by
  have h := (d.center c.i c.k).mp ((c.center c.i c.k).mpr ⟨rfl,rfl⟩)
  have hj : c.j = d.j := by
    rcases (d.plane c.i c.j).mp c.first with e | e
    · exact e.2
    · exact False.elim (d.left_ne (h.1.symm.trans e.1))
  obtain ⟨hi,hk⟩ := h
  cases c
  cases d
  congr

/-- The continuous object used by the classical parameter at each weight. -/
def weightObject (γ : Weight n) : FiniteRepresentation.ContinuousObjects.{0,0} RealWeil :=
  ⟨(constituent component_square ht φ γ).toFiniteRepresentation,
    constituent_continuous ht component_square φ γ⟩

/-- Choose the plane presentation on each chain and use compactness elsewhere. -/
def presentations (γ : Weight n) : RealPresentation (weightObject ht φ γ) :=
  if h : Nonempty (WeightChain L γ) then
    h.some.planePresentation ht φ (h.some.planeCharacter_eq φ) rfl
  else
    Classical.choice (RealPresentation.nonempty_of_hasRelativelyCompactImage _
      (constituent_compact component_square ht φ hφ γ))

/-- The resulting family of blocks, retaining multiplicity within each weight. -/
def blocks (γ : Weight n) : RealBlocks :=
  .ofCompact (presentations ht φ hφ γ) (constituent_compact component_square ht φ hφ γ)

namespace WeightChain

variable (c : WeightChain L β)

theorem blocks_plane : (blocks ht φ hφ β).blocks = [.induced (c.planeCharacter φ)] := by
  change (presentations ht φ hφ β).blocks = _
  have h : Nonempty (WeightChain L β) := ⟨c⟩
  rw [presentations, dite_eq_left h, c.unique h.some]
  rfl

/-- The center character selected by the simultaneous family. -/
def central : RealCharacterData :=
  c.centerCharacter ht φ (presentations ht φ hφ (β + β)) rfl

theorem blocks_center : (blocks ht φ hφ (β + β)).blocks = [.character (c.central ht φ hφ)] :=
  c.center_blocks ht φ (presentations ht φ hφ (β + β)) rfl

def familyBracket : WeilBracket (c.planeCharacter φ) (c.central ht φ hφ) :=
  c.bracket ht φ (presentations ht φ hφ (β + β)) rfl (c.planeCharacter_eq φ)

theorem central_exponent : (c.central ht φ hφ).exponent = 2 * (c.planeCharacter φ).exponent :=
  (c.familyBracket ht φ hφ).exponent_eq

theorem central_even : Even ((c.planeCharacter φ).weight + 1 - (c.central ht φ hφ).parity.val) :=
  (c.familyBracket ht φ hφ).even

local notation "A" => φ.unitaryAngular
local notation "ha" => φ.unitaryAngular_bounded hφ

theorem angular_spectrum (d : ℕ+) :
    WallSpectrum.real 1 1 one_pos [(d, blocks ht A ha β), (2 * d, blocks ht A ha (β + β))] =
      spectrum d (c.planeCharacter A).weight (c.central ht A ha).parity :=
  (c.familyBracket ht A ha).spectrum_eq d (c.angular_exponent φ)
    (c.blocks_plane ht A ha) (c.blocks_center ht A ha)

end WeightChain

open private plane_eq center_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergBracket
open Langlands.LocalFactor.Archimedean.RealSwapGamma Langlands.Archimedean

/-- The dual direction negates the angular weight and preserves central parity. -/
theorem spectrum_dual (d : ℕ+) (k : ℤ) (e : Fin 2) :
    (spectrum d k e).dual = spectrum d (-k) e := by
  have hp : (characterOfParams k 0).inverse = characterOfParams (-k) 0 :=
    plane_eq (χ := (characterOfParams k 0).inverse) (neg_zero : -(0 : ℂ) = 0)
  have hc : (RealJacquetFrobenius.charData e 0).inverse = RealJacquetFrobenius.charData e 0 :=
    center_eq (η := (RealJacquetFrobenius.charData e 0).inverse) (neg_zero : -(0 : ℂ) = 0)
  simp [spectrum, WallSpectrum.dual, WallSpectrum.real, WallBlock.dual, RealBlocks.dual,
    RealBlocks.singleCharacter, dualRealBlock, hp, hc]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
