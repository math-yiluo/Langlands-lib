import Langlands.Stabilization.Local.Weighted.TwistedHeight
import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.GroupScheme.Rational.SplitComponentLeviPoints

/-! # Passage through a central covering on local test functions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

/-- Compact tests vanishing outside the indicated set. -/
def coverTests {Y : Type} [TopologicalSpace Y] (V : Set Y) : Submodule ℂ (SchwartzBruhat Y) where
  carrier := {f | ∀ y, y ∉ V → f y = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg y hy
    change f y + g y = 0
    rw [hf y hy, hg y hy, add_zero]
  smul_mem' := by
    intro c f hf y hy
    change c • f y = 0
    rw [hf y hy, smul_zero]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Rational point hypotheses for the local chart of MW III.3.1.
`q` is the map on the star factor and `Z` is the central factor in the target. -/
structure CentralCoverChart (G S : SourceSpace F) where
  untwisted : G.α = Iso.refl _
  starUntwisted : S.α = Iso.refl _
  starCharacter : S.D.ω = 1
  q : S.G ⟶ G.G
  Z : Subgroup (rationalPoints G.G)
  central : ∀ z : Z, ∀ g, z.val * g = g * z.val
  trivial : ∀ z : Z, ∀ x, G.D.ω (z.val * rationalPoints.map q x) = 1
  openMap : IsOpenMap (fun zx : Z × rationalPoints S.G => zx.1.val * rationalPoints.map q zx.2)
  upstairs : Set (rationalPoints S.G)
  one_mem : 1 ∈ upstairs
  isOpen : IsOpen upstairs
  unique : ∀ (z z' : Z) x x', x ∈ upstairs → x' ∈ upstairs →
    z.val * rationalPoints.map q x = z'.val * rationalPoints.map q x' → x = x'
  lifted : ∀ u : rationalPoints G.G, ∀ x ∈ upstairs, ∃ y ∈ upstairs,
    u⁻¹ * rationalPoints.map q x * u = rationalPoints.map q y
  compactHeight : ∀ h, IsCompact {z : Z | (twistedHeight G.α).height z.val = h}

namespace CentralCoverChart

variable {G S : SourceSpace F} (C : CentralCoverChart G S)

abbrev proj := rationalPoints.map C.q

/-- The open subset on the target group. -/
def downstairs : Set (rationalPoints G.G) :=
  {g | ∃ z : C.Z, ∃ x ∈ C.upstairs, g = z.val * C.proj x}

/-- Representatives for the left cosets of the full image including the centre. -/
def Representatives (U : Finset (rationalPoints G.G)) : Prop :=
  ∀ g, ∃! u, u ∈ U ∧ ∃ z : C.Z, ∃ x, g = z.val * C.proj x * u

/-- The weighted restriction in III.3.1, extended by zero off the star neighborhood. -/
def average (U : Finset (rationalPoints G.G)) (f : rationalPoints G.G → ℂ)
    (x : rationalPoints S.G) : ℂ :=
  if x ∈ C.upstairs then
    (U.card : ℂ)⁻¹ * ∑ u ∈ U, (G.D.ω u : ℂ) * f (u⁻¹ * C.proj x * u)
  else 0

end CentralCoverChart

/-- Existence and uniqueness of the two passage maps on actual tests. -/
def CoverTestsLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S) (U : Finset (rationalPoints G.G)), C.Representatives U →
    IsOpen C.downstairs ∧ U.Nonempty ∧
    (∃! pull : coverTests C.downstairs →ₗ[ℂ] coverTests C.upstairs,
      ∀ f x, (pull f).val x = C.average U f.val x) ∧
    (∃! push : coverTests C.upstairs →ₗ[ℂ] (twistedHeight G.α).ac,
      ∀ φ, (∀ g, g ∉ C.downstairs → (push φ).val g = 0) ∧
        ∀ z : C.Z, ∀ x ∈ C.upstairs, (push φ).val (z.val * C.proj x) = φ.val x)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.average
#check Langlands.Stabilization.Local.Weighted.CoverTestsLaws
