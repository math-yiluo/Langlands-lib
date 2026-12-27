import Langlands.Endoscopy.GeometricTransfer.KRealDual
import Langlands.Endoscopy.GeometricTransfer.KCycleRows

/-! # Dual torus generators for the shifts of a real matching family -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer KFrame RealCycles LocalDuality

variable {K : MW.KSpace} {p : K.points}
local notation "L" => AlgebraicClosure ℝ

namespace KFrame
variable (m : RegularModel (K.θ p.1) p.2) (hθ : FiniteGeometricOuterOrder (K.θ p.1))
  (hT : IsTorus m.full.toGrp)
local notation "H" => (classSubgroup m hθ)
local notation "S" => (fixedDual (torusAction ℝ L m.full))

/-- Restrict the sign character of a fixed point to the subgroup of rational classes. -/
def dualCharacter (hT : IsTorus m.full.toGrp) : S →* H →* ℂˣ :=
  MonoidHom.mk' (fun s => (tate m.full hT s).comp (H).subtype) (by
    intro s t
    rw [map_mul]
    rfl)

theorem dualCharacter_surjective : Function.Surjective (dualCharacter m hθ hT) := by
  intro χ
  obtain ⟨ψ, hψ⟩ := extend_character m hθ χ
  obtain ⟨s, rfl⟩ := tate_surjective m.full hT ψ
  exact ⟨s, MonoidHom.ext hψ⟩

/-- The quotient of the fixed dual by the annihilator of the rational classes. -/
def dualQuotient : (S ⧸ (dualCharacter m hθ hT).ker) ≃* (H →* ℂˣ) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (dualCharacter_surjective m hθ hT)

theorem dualQuotient_card : Nat.card (S ⧸ (dualCharacter m hθ hT).ker) = Nat.card H := by
  have := finite_classSubgroup m hθ
  have : NeZero (Monoid.exponent H) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H ℂ
  exact Nat.card_congr ((dualQuotient m hθ hT).trans e).toEquiv

end KFrame

namespace KDiagram.OrbitRows
open KOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
variable {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E}
  {m : RegularModel (K.θ p.1) p.2} {hθ : FiniteGeometricOuterOrder (K.θ p.1)}
  {I J : Type} {a : I → Column K} {δ : J → Z.RegularRow R}
  (B : Z.OrbitRows R p m hθ a δ) (hT : IsTorus m.full.toGrp)
local notation "H" => (classSubgroup m hθ)
local notation "S" => (fixedDual (torusAction ℝ L m.full))
local notation "A" => (affinePoints m.full.toGrp (CommAlgCat.of ℝ L))
local notation "φ" => (dualCharacter m hθ hT)

/-- From each row a change of cycles projects to the given point modulo the
annihilator. The new row, projection and variation can depend on the old row. -/
def liftable : Set S := {s | ∀ j, ∃ (k : J) (D : Variation A) (t : S),
  B.CycleChange D j k ∧ Projects m.full hT D t ∧ t / s ∈ (φ).ker}

/-- Common liftable points generate modulo the annihilator. -/
def Generates : Prop := Subgroup.closure (B.liftable hT ∪ ((φ).ker : Set S)) = ⊤

variable {B hT}

private theorem div_ker {U V : Type} [CommGroup U] [CommGroup V] (f : U →* V)
    (t s : U) (h : t / s ∈ f.ker) : f t = f s := by
  rw [MonoidHom.mem_ker, map_div, div_eq_one] at h
  exact h

private theorem generate {U V : Type} [CommGroup U] [CommGroup V] (f : U →* V)
    (hf : Function.Surjective f) (W : Subgroup V) (P : Set U)
    (hg : Subgroup.closure (P ∪ (f.ker : Set U)) = ⊤)
    (hp : ∀ s ∈ P, f s ∈ W) (v : V) : v ∈ W := by
  have hle : ⊤ ≤ W.comap f := by
    rw [← hg, Subgroup.closure_le]
    rintro s (hs | hs)
    · exact hp s hs
    · change f s ∈ W
      rw [show f s = 1 from hs]
      exact W.one_mem
  obtain ⟨s, rfl⟩ := hf v
  exact hle (Subgroup.mem_top s)

theorem shift_of_projection {j k : J} {D : Variation A} {t : S}
    (hc : B.CycleChange D j k) (hp : Projects m.full hT D t) :
    B.Shift (φ t) j k := by
  have e : D.character.comp (H).subtype = φ t :=
    congrArg (fun f : TorusH1 ℝ L m.full →* ℂˣ => f.comp (H).subtype)
      (Projects.character m.full hT (D := D) (s := t) hp)
  exact Eq.mp (congrArg (fun χ => B.Shift χ j k) e)
    (CycleChange.shift (B := B) (D := D) (j := j) (k := k) hc)

theorem allows_of_liftable {s : S} (h : s ∈ B.liftable hT) : B.Allows (φ s) := by
  intro j
  obtain ⟨k, D, t, hc, hp, he⟩ := h j
  have ht : φ t = φ s := div_ker φ t s he
  have hs := shift_of_projection (B := B) (hT := hT) (j := j) (k := k) (D := D) (t := t) hc hp
  exact ⟨k, Eq.mp (congrArg (fun χ => B.Shift χ j k) ht) hs⟩

theorem Generates.allows (h : B.Generates hT) (χ : H →* ℂˣ) : B.Allows χ :=
  generate φ (dualCharacter_surjective m hθ hT) B.shifts (B.liftable hT) h
    (fun s hs => allows_of_liftable (B := B) (hT := hT) (s := s) hs) χ

theorem Generates.separates (h : B.Generates hT) : B.Separates := by
  intro x hx
  obtain ⟨s, hs⟩ := tate_detect m.full hT x.val (fun he => hx (Subtype.ext he))
  refine ⟨φ s, h.allows (φ s), ?_⟩
  intro he
  have e : (-1 : ℂˣ) = 1 := hs.symm.trans he
  have : (-1 : ℂ) = 1 := congrArg Units.val e
  norm_num at this

end KDiagram.OrbitRows
end Langlands.Endoscopy.GeometricTransfer
