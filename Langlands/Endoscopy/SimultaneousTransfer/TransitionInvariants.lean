import Langlands.Endoscopy.SimultaneousTransfer.TransitionQuotient
import Langlands.Endoscopy.SimultaneousTransfer.TransitionWeyl
import Mathlib.RepresentationTheory.Invariants

/-! # Taking stable invariants in two steps for a Levi datum -/
noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {Y : StableSpace F}

namespace LocalMatching.Automorphisms
variable {A : LocalMatching M Y} (D : A.Automorphisms.{u,v}) (L : SourceLevi X M)
  (lifts : D.Lifts L) (laws : DescentLaws.{u})

/-- The action on stable classes, viewed as a linear representation. -/
def stable : Representation ℂ D.R Y.tests.Q where
  toFun g := (D.action.stableAction D.matched laws g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- Invariants for the representatives acting by rational inner conjugations
on the source. The action on the stable space may be nontrivial. -/
def kernelFixed : Submodule ℂ Y.tests.Q :=
  Representation.invariants ((D.stable laws).comp (D.weyl L lifts).ker.subtype)

/-- The image subgroup in the rational Weyl group acts on the first space
of invariants by the quotient representation. -/
def onKernelFixed : Representation ℂ (D.weyl L lifts).range (D.kernelFixed L lifts laws) :=
  ((D.stable laws).quotientToInvariants (D.weyl L lifts).ker).comp
    (QuotientGroup.quotientKerEquivRange (D.weyl L lifts)).symm.toMonoidHom

theorem onKernelFixed_apply (g : D.R) (x : D.kernelFixed L lifts laws) :
    (D.onKernelFixed L lifts laws ((D.weyl L lifts).rangeRestrict g) x).val =
      D.action.stableAction D.matched laws g x.val := by
  let e := QuotientGroup.quotientKerEquivRange (D.weyl L lifts)
  have h : e.symm ((D.weyl L lifts).rangeRestrict g) = QuotientGroup.mk g :=
    e.symm_apply_apply (QuotientGroup.mk g)
  change (((D.stable laws).quotientToInvariants (D.weyl L lifts).ker)
    (e.symm ((D.weyl L lifts).rangeRestrict g)) x).val = _
  rw [h]
  rfl

theorem invariant_iff (x : Y.tests.Q) :
    (∀ a ∈ D.symmetries.group laws, a x = x) ↔
      ∃ hx : x ∈ D.kernelFixed L lifts laws,
        (⟨x, hx⟩ : D.kernelFixed L lifts laws) ∈ (D.onKernelFixed L lifts laws).invariants := by
  change (∀ a ∈ (D.action.symmetries D.matched).group laws, a x = x) ↔ _
  rw [← D.action.stableAction_range D.matched laws]
  constructor
  · intro h
    have hx : x ∈ D.kernelFixed L lifts laws := fun g => h _ ⟨g.val, rfl⟩
    refine ⟨hx, ?_⟩
    intro w
    obtain ⟨g, rfl⟩ := (D.weyl L lifts).rangeRestrict_surjective w
    apply Subtype.ext
    rw [D.onKernelFixed_apply]
    exact h _ ⟨g, rfl⟩
  · rintro ⟨hx, hw⟩ _ ⟨g, rfl⟩
    exact (D.onKernelFixed_apply L lifts laws g ⟨x, hx⟩).symm.trans
      (congrArg Subtype.val (hw ((D.weyl L lifts).rangeRestrict g)))

variable (N : Subgroup D.R) [N.Normal] (inner : ∀ g ∈ N, D.action.Inner g)

/-- The Weyl projection after removing inner representative changes. -/
def quotientWeyl : D.R ⧸ N →* L.Weyl :=
  QuotientGroup.lift N (D.weyl L lifts) (by
    intro g hg
    obtain ⟨b, _, hb, _⟩ := inner g hg
    exact (D.mem_ker_iff L lifts g).mpr ⟨b, hb⟩)

theorem quotientWeyl_range : (D.quotientWeyl L lifts N inner).range = (D.weyl L lifts).range := by
  ext a
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, rfl⟩

/-- The first invariant space is unchanged by removing inner changes, using
both the quotient Weyl projection and the quotient stable action. -/
theorem kernelFixed_iff_quotient (x : Y.tests.Q) : x ∈ D.kernelFixed L lifts laws ↔
    ∀ w ∈ (D.quotientWeyl L lifts N inner).ker,
      D.action.quotientAction D.matched laws N inner w x = x := by
  constructor
  · intro hx w hw
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    exact hx ⟨g, hw⟩
  · intro hx g
    exact hx (QuotientGroup.mk g.val) g.property

end LocalMatching.Automorphisms

namespace LocalFamily.Transitions
variable {Z : LocalFamily.{u,w} F} (D : Z.Transitions.{u,v,w}) (laws : DescentLaws.{u})

/-- The actual lower fixed space of the diagram is obtained by first taking
kernel invariants and then invariants for the Weyl image. -/
theorem fixed_lower_iff (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p)
    (x : (Z.Y i).tests.Q) :
    x ∈ (D.family.diagram laws).fixed i ↔
      ∃ hx : x ∈ (D.lower p i hi).kernelFixed (Z.sourceLevi p) (D.lifts p i hi) laws,
        ⟨x, hx⟩ ∈ ((D.lower p i hi).onKernelFixed (Z.sourceLevi p) (D.lifts p i hi) laws).invariants := by
  change (∀ a ∈ (D.sym i).group laws, a x = x) ↔ _
  rw [D.sym_lower p i hi]
  exact (D.lower p i hi).invariant_iff (Z.sourceLevi p) (D.lifts p i hi) laws x

variable (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p)
local notation "W" => MonoidHom.range
  (LocalMatching.Automorphisms.weyl (D.lower p i hi) (Z.sourceLevi p) (D.lifts p i hi))
local notation "K" => LocalMatching.Automorphisms.kernelFixed (D.lower p i hi)
  (Z.sourceLevi p) (D.lifts p i hi) laws
local notation "ρ" => LocalMatching.Automorphisms.onKernelFixed (D.lower p i hi)
  (Z.sourceLevi p) (D.lifts p i hi) laws

/-- The Weyl average from the kernel invariants onto the full lower fixed space. -/
def projectLower : K →ₗ[ℂ] (D.family.diagram laws).fixed i := by
  let : Fintype W := Fintype.ofFinite _
  let : Invertible (Fintype.card W : ℂ) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  refine ((K).subtype.comp (ρ).averageMap).codRestrict _ fun x => ?_
  exact (D.fixed_lower_iff laws p i hi _).mpr ⟨((ρ).averageMap x).property, (ρ).averageMap_invariant x⟩

theorem projectLower_eq (x : K) (hx : x.val ∈ (D.family.diagram laws).fixed i) :
    (D.projectLower laws p i hi x).val = x.val := by
  let : Fintype W := Fintype.ofFinite _
  let : Invertible (Fintype.card W : ℂ) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  obtain ⟨_, h⟩ := (D.fixed_lower_iff laws p i hi x.val).mp hx
  exact congrArg Subtype.val ((ρ).averageMap_id x h)

theorem projectLower_surjective : Function.Surjective (D.projectLower laws p i hi) := by
  intro x
  obtain ⟨hx, _⟩ := (D.fixed_lower_iff laws p i hi x.val).mp x.property
  exact ⟨⟨x.val, hx⟩, Subtype.ext (D.projectLower_eq laws p i hi ⟨x.val, hx⟩ x.property)⟩

end LocalFamily.Transitions

end Langlands.Endoscopy.SimultaneousTransfer
