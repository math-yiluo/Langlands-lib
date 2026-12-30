import Langlands.Ngo.Hitchin.PicardPrincipalLabels

/-! # Marked and unmarked local Picard classes -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- Families supported on finitely many closed points and trivial on the marks. -/
def awayClasses {I : Type u} [TopologicalSpace I] (s : Finset I) (L : I → Type v)
    [∀ i, CommGroup (L i)] : Subgroup (∀ i, L i) where
  carrier := {f | (∀ x ∈ s, f x = 1) ∧ ∃ t : Finset I, (∀ x : t, IsClosed ({x.val} : Set I)) ∧
    ∀ x ∉ t, f x = 1}
  one_mem' := ⟨fun _ _ => rfl, ∅, by simp, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, t, ht, hf'⟩ ⟨hg, r, hr, hg'⟩
    refine ⟨fun x hx => by rw [Pi.mul_apply, hf x hx, hg x hx, one_mul], t ∪ r, ?_, ?_⟩
    · intro x
      rcases Finset.mem_union.mp x.property with hx | hx
      · exact ht ⟨_, hx⟩
      · exact hr ⟨_, hx⟩
    · intro x hx
      rw [Pi.mul_apply, hf' x (fun h => hx (Finset.mem_union_left _ h)),
        hg' x (fun h => hx (Finset.mem_union_right _ h)), one_mul]
  inv_mem' := by
    rintro f ⟨hf, t, ht, hf'⟩
    exact ⟨fun x hx => by rw [Pi.inv_apply, hf x hx, inv_one], t, ht,
      fun x hx => by rw [Pi.inv_apply, hf' x hx, inv_one]⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k k))) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local notation "R₀" => CommAlgCat.of k k

variable [NoetherianSpace X.left] {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

attribute [local instance] rationalLabelGroup
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "J₀" => Grp.X (H₀)
local notation "I₀" => unit X R₀ a J
local notation "K₀" => (genericTest X ⟶ J₀)
variable (s : Finset X.left)
local notation "δ₀" => fun x : s => δ x
local notation "A₀" => (awayClasses s (localLabel X R₀ δ a J))
local notation "Z₀" => LoopPicard X R₀ s δ₀ a J

/-- Restrict a rational frame's local classes to the complement, filling marks with units. -/
def awayPart (B : Picard X J a) (p : genericTest X ⟶ B.X) : A₀ := by
  refine ⟨fun x => if x ∈ s then 1 else rationalLabels X δ a B p x,
    fun x hx => ite_eq_left hx, ?_⟩
  obtain ⟨t, _, ht, w, hw⟩ := exists_spreadAway X ∅ (by simp) p
  refine ⟨t, ht, ?_⟩
  intro x hx
  dsimp only
  split
  · rfl
  · rw [← hw, rationalLabels_open]
    unfold frameFamily extendLabels
    rw [dite_eq_right hx]
    rfl

/-- Restriction to the marks. -/
def markedPart (B : Picard X J a) (p : genericTest X ⟶ B.X) : Z₀ :=
  fun x => rationalLabels X δ a B p x

local notation "a₀" => awayPart X δ a s
local notation "m₀" => markedPart X δ a s
local notation "e₀" => extendLabels X R₀ s δ a

theorem awayPart_apply (B : Picard X J a) (p : genericTest X ⟶ B.X)
    (x : X.left) (hx : x ∉ s) : (a₀ B p).val x = rationalLabels X δ a B p x := ite_eq_right hx

omit [IsAlgClosed k] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
  [IsSeparated X.hom] [NoetherianSpace X.left] in
theorem extendLabels_off (z : Z₀) (x : X.left) (hx : x ∉ s) : e₀ z x = 1 := by
  unfold extendLabels
  rw [dite_eq_right hx]
  rfl

theorem rationalLabels_split (B : Picard X J a) (p : genericTest X ⟶ B.X) :
    rationalLabels X δ a B p = (a₀ B p).val * e₀ (m₀ B p) := by
  funext x
  rw [Pi.mul_apply]
  by_cases hx : x ∈ s
  · rw [(a₀ B p).property.1 x hx, one_mul]
    exact (extendLabels_mem X R₀ s δ a (m₀ B p) ⟨x, hx⟩).symm
  · rw [awayPart_apply X δ a s B p x hx, extendLabels_off X δ a s _ x hx, mul_one]

local notation "π₀" => principalLabels X δ a χ h P E

theorem principalLabels_split_iff (g : K₀) (z : Z₀) (A D : A₀) :
    π₀ g * A.val = D.val * e₀ z ↔ m₀ I₀ g = z ∧ a₀ I₀ g * A = D := by
  constructor
  · intro he
    constructor
    · funext x
      have he' := congrFun he x.val
      rw [Pi.mul_apply, Pi.mul_apply, A.property.1 x x.property, D.property.1 x x.property,
        mul_one, one_mul, extendLabels_mem] at he'
      exact he'
    · apply Subtype.ext
      funext x
      change (a₀ I₀ g).val x * A.val x = D.val x
      by_cases hx : x ∈ s
      · rw [(a₀ I₀ g).property.1 x hx, A.property.1 x hx, D.property.1 x hx, one_mul]
      · have he' := congrFun he x
        rw [Pi.mul_apply, Pi.mul_apply, extendLabels_off X δ a s _ x hx, mul_one] at he'
        rw [awayPart_apply X δ a s I₀ g x hx]
        exact he'
  · rintro ⟨rfl, rfl⟩
    rw [principalLabels_apply, rationalLabels_split X δ a s I₀ g, Subgroup.coe_mul,
      mul_right_comm]

/-- A rationally framed representative of a family of local classes. -/
structure AwayRepresentative (A : A₀) where
  torsor : Picard X J a
  frame : genericTest X ⟶ torsor.X
  labels : rationalLabels X δ a torsor frame = A.val

/-- Glue a representative on a finite closed support of the unmarked family. -/
def realizeAway (A : A₀) : AwayRepresentative X δ a s A := by
  let t := A.property.2.choose
  let ht := A.property.2.choose_spec.1
  let d := fun x : t => δ x
  let q := geometricReferenceSections X k t d ht a χ h P
  let z : LoopPicard X R₀ t d a J := fun x => A.val x
  refine ⟨_, loopRationalFrame X δ a χ h P E t ht q ⊤ z, ?_⟩
  rw [rationalLabels_loopRationalFrame]
  funext x
  by_cases hx : x ∈ t
  · exact extendLabels_mem X R₀ t δ a z ⟨x, hx⟩
  · exact (extendLabels_off X δ a t z x hx).trans (A.property.2.choose_spec.2 x hx).symm

end Langlands.Ngo.Hitchin.DiscProduct
