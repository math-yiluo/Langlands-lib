import Langlands.Endoscopy.SimultaneousTransfer.FactorVariation

/-! # Transfer factor variation from characters and rational translations -/
noncomputable section
universe u v z
open Filter Topology
namespace Langlands.Endoscopy.SimultaneousTransfer
open Principal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {F : Type u} [Field F] {H : Type u} [Group H] [TopologicalSpace H]
  {T : Type z} [TopologicalSpace T] {a : T} {h : T → H}

namespace RootTerm

/-- A root norm on a fixed group of translations, in the root field at the center. -/
structure NormCharacter (r : RootTerm F) (H : Type u) [Group H] [TopologicalSpace H] where
  [topology : TopologicalSpace r.K]
  [division : IsTopologicalDivisionRing r.K]
  [small : NonarchimedeanGroup r.Kˣ]
  character : Continuous r.χ
  weight : H →* r.Kˣ
  continuous : Continuous (fun b => (weight b : r.K))

variable {r : RootTerm F} (c : r.NormCharacter H)

def motion (ha : h a = 1) (ht : Tendsto h (𝓝 a) (𝓝 1)) : r.Motion a := by
  let := c.topology
  let := c.division
  let := c.small
  refine { character := c.character, z := fun t => r.norm * c.weight (h t),
           center := by rw [ha, map_one, mul_one], continuous := ?_ }
  have hc : ContinuousAt h a := by rwa [ContinuousAt, ha]
  exact continuousAt_const.mul (c.continuous.continuousAt.comp hc)

end RootTerm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace PairingTerm

/-- Rational translation in the degree-one torus of the geometric complex.
Only the pairing against the chosen dual cycle enters the continuity assumption. -/
structure RationalShift (q : PairingTerm F) (H : Type u) [Group H] [TopologicalSpace H] where
  shift : H →* q.S
  invariant : ∀ b σ, q.X.act₁ σ (shift b) = shift b
  regular : q.X.regular 1
  continuous : Continuous (fun b => q.pairing.pair (1, shift b) q.dual)

namespace RationalShift
variable {q : PairingTerm F} (c : q.RationalShift H)

def cycle : H →* ((GaloisSide F → q.U) × q.S) := (1 : H →* (GaloisSide F → q.U)).prod c.shift

theorem closed (b : H) : q.X.IsCycle (c.cycle b) := by
  refine ⟨c.regular, ?_, ?_⟩
  · intro σ τ
    change (1 : q.U) = 1 * q.X.act₀ σ 1
    rw [map_one, one_mul]
  · intro σ
    change q.X.d 1 = (c.shift b)⁻¹ * q.X.act₁ σ (c.shift b)
    rw [map_one, c.invariant, inv_mul_cancel]

theorem shifted (b : H) : q.X.IsCycle (q.geometric * c.cycle b) := by
  obtain ⟨hr, hc, he⟩ := q.geometric_cycle
  change q.X.IsCycle (q.geometric.1 * 1, q.geometric.2 * c.shift b)
  rw [mul_one]
  refine ⟨hr, hc, fun σ => ?_⟩
  change q.X.d (q.geometric.1 σ) =
    (q.geometric.2 * c.shift b)⁻¹ * q.X.act₁ σ (q.geometric.2 * c.shift b)
  rw [he, map_mul, c.invariant, mul_inv_rev]
  rw [← mul_assoc, mul_assoc (c.shift b)⁻¹, mul_comm (c.shift b)⁻¹, mul_assoc,
    inv_mul_cancel, mul_one]

end RationalShift
end PairingTerm

namespace Bifactor
variable {D : Type v} (b : Bifactor F D)

/-- Root and pairing data on a single displacement group at a matching pair. -/
structure Translation (x : D) (H : Type u) [Group H] [TopologicalSpace H] where
  base : D
  roots : ∀ i, ((b.roots x).term i).NormCharacter H
  shift : (b.cycles x base).RationalShift H

namespace Translation
variable {b} {x : D} (c : b.Translation x H)

/-- Compare at a translated pair using orbit reindexing and maps of both complexes. -/
def Describes (y : D) (g : H) : Prop :=
  (∃ e : (b.roots x).Orbit ≃ (b.roots y).Orbit, ∀ i, ∃ hn,
    Transport (((b.roots x).term i).replaceNorm
      (((b.roots x).term i).norm * (c.roots i).weight g) hn) ((b.roots y).term (e i))) ∧
  PairingRestriction ((b.cycles x c.base).translate (c.shift.cycle g) (c.shift.shifted g))
    (b.cycles y c.base)

variable [NonarchimedeanGroup H] {y : T → D}

def variation (m : b.Translation (y a) H) (ha : h a = 1) (ht : Tendsto h (𝓝 a) (𝓝 1))
    (hs : ∀ᶠ t in 𝓝 a, m.Describes (y t) (h t)) : b.Variation y a where
  base := m.base
  roots := {
    move := fun i => RootTerm.motion (m.roots i) ha ht
    identify := hs.mono fun _ h => h.1 }
  pairing := {
    H := H
    cycle := m.shift.cycle
    closed := m.shift.closed
    shifted := m.shift.shifted
    character := m.shift.continuous
    z := h
    tends := ht
    identify := hs.mono fun _ h => h.2 }

end Translation
end Bifactor
end Langlands.Endoscopy.SimultaneousTransfer
