import Langlands.Endoscopy.SimultaneousTransfer.RowQuotient
import Langlands.Endoscopy.SimultaneousTransfer.RegularFiber
import Langlands.Endoscopy.SimultaneousTransfer.CentralQuotient

/-! # Relative characters and the regular target orbits

`RelativeLabel.byCharacter` and `fullVariation_of_relativeLabels` use row diagrams witnessed by
geometric data with `TransferFactor.Toral.IsTorusCorrespondence`. The definition of
`RelativeLabel` itself is an equality of values on classes.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme LocalDuality
open scoped PointInstances

universe u w z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {p : Regular Z.X.α}

local notation "K" => AlgebraicClosure F
local notation "m" => Z.X.D.model p
local notation "H" => TorusH1 F K (RegularModel.full (m))
local notation "S" => Z.rationalClasses p
local notation "X" => (↥(S) →* ℂˣ)

namespace RowAt
variable {r s b : Z.RowAt p}

/-- The multiplier of the normalized factor of `b` giving that of `r`. -/
abbrev RelativeLabel (r b : Z.RowAt p) (χ : ↥(Z.rationalClasses p) →* ℂˣ) : Prop :=
  ∀ a : (m).ClassKernel, r.classRatio b a = χ (Z.toClasses p a)

variable {χ ξ : ↥(Z.rationalClasses p) →* ℂˣ}

theorem RelativeLabel.mul (h : r.RelativeLabel s χ) (k : s.RelativeLabel b ξ) :
    r.RelativeLabel b (χ * ξ) := by
  intro a
  exact (r.classRatio_mul s b a).symm.trans (congrArg₂ (· * ·) (h a) (k a))

theorem RelativeLabel.eq_of_orbit (h : r.RelativeLabel b χ) (k : s.RelativeLabel b ξ)
    (compat : Z.Compatible) (he : Z.rowOrbit r.index = Z.rowOrbit s.index) : χ = ξ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := (Z.toClasses p).surjective x
  exact (h a).symm.trans ((congrFun (r.classRatio_orbit s b compat he) a).trans (k a))

theorem ByCharacter.relativeLabel {ψ : H →* ℂˣ} (h : r.ByCharacter b ψ) :
    r.RelativeLabel b (ψ.comp (S).subtype) := by
  intro a
  let R := Z.representatives b.index
  obtain ⟨i, rfl⟩ := (R.classEquiv (m) b.mem).surjective a
  have ha := R.classEquiv_spec (m) b.mem i
  exact (h i.val (R.classes.mem i) _ ha).classRatio_eq ha

theorem ChangesBy.relativeLabel {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {D : DualChange A} {f : H →* TorusH1 F K A} (h : r.ChangesBy b D f) :
    r.RelativeLabel b ((D.character.comp f).comp (S).subtype) :=
  h.byCharacter.relativeLabel

theorem RelativeLabel.byCharacter (h : r.RelativeLabel b χ)
    (hr : (Z.main r.index.1).HasRowDiagrams) (hb : (Z.main b.index.1).HasRowDiagrams)
    {ψ : H →* ℂˣ} (he : ψ.comp (S).subtype = χ) : r.ByCharacter b ψ := by
  intro q hq a ha
  apply (shift_iff_classRatio hr hb ha).mpr
  exact (h a).trans (DFunLike.congr_fun he.symm (Z.toClasses p a))

end RowAt

/-- All relative characters at the anchor of a full variation. -/
theorem FullVariation.relativeLabels (v : Z.FullVariation p) :
    ∃ b : Z.RowAt p, ∀ χ : X, ∃ r : Z.RowAt p, r.RelativeLabel b χ := by
  obtain ⟨b, hb⟩ := v
  refine ⟨b, fun χ => ?_⟩
  obtain ⟨ψ, hψ⟩ := (m).extend_character Z.X.D.reductive
    ((m).throughTorus Z.X.D.reductive Z.X.D.finiteOrder) χ
  obtain ⟨r, hr⟩ := hb ψ
  have he : ψ.comp (S).subtype = χ := MonoidHom.ext hψ
  exact ⟨r, he ▸ RowAt.ByCharacter.relativeLabel (r := r) (b := b) (ψ := ψ) hr⟩

theorem fullVariation_of_relativeLabels {b : Z.RowAt p}
    (hb : (Z.main b.index.1).HasRowDiagrams)
    (h : ∀ χ : X, ∃ r : Z.RowAt p, (Z.main r.index.1).HasRowDiagrams ∧ r.RelativeLabel b χ) :
    Z.FullVariation p := by
  refine ⟨b, fun ψ => ?_⟩
  obtain ⟨r, hr, hc⟩ := h (ψ.comp (S).subtype)
  exact ⟨r, hc.byCharacter hr hb (ψ := ψ) rfl⟩

namespace ClassChart
variable {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T)
local notation "O" => C.rowOrbits (C.source p.val)

/-- Geometric conditions at a fixed parameter. Each orbit has a labeled row
through `p`, and indistinguishable normalized rows are related by row moves. -/
structure OrbitLabels (b : Z.RowAt p) : Prop where
  covers : ∀ o ∈ O, ∃ (r : Z.RowAt p) (χ : X), Z.rowOrbit r.index = o ∧ r.RelativeLabel b χ
  separates : ∀ r s : Z.RowAt p, (∀ a, r.classRatio s a = 1) → Z.rowOrbit r.index = Z.rowOrbit s.index

omit [CharZero F] in
theorem rowOrbit_mem (r : Z.RowAt p) : Z.rowOrbit r.index ∈ O :=
  ⟨r.index, (C.matching _ _ p r.mem).1.symm, rfl⟩

namespace OrbitLabels
variable {C} {b : Z.RowAt p} (h : C.OrbitLabels b)

/-- The unique relative character of a target orbit, computed using a lift. -/
def character (o : ↥(O)) : X := (h.covers o.val o.property).choose_spec.choose

theorem spec (o : ↥(O)) : ∃ r : Z.RowAt p,
    Z.rowOrbit r.index = o.val ∧ r.RelativeLabel b (h.character o) :=
  ⟨_, (h.covers o.val o.property).choose_spec.choose_spec⟩

theorem injective : Function.Injective h.character := by
  intro o t he
  obtain ⟨r, hr, hχ⟩ := h.spec o
  obtain ⟨s, hs, hξ⟩ := h.spec t
  apply Subtype.ext
  rw [← hr, ← hs]
  apply h.separates
  intro a
  have e : r.classRatio b a = s.classRatio b a :=
    (hχ a).trans ((DFunLike.congr_fun he (Z.toClasses p a)).trans (hξ a).symm)
  exact mul_right_cancel ((r.classRatio_mul s b a).trans (e.trans (one_mul _).symm))

theorem eval (compat : Z.Compatible) (r : Z.RowAt p) :
    r.RelativeLabel b (h.character ⟨_, C.rowOrbit_mem r⟩) := by
  obtain ⟨s, hs, hc⟩ := h.spec ⟨_, C.rowOrbit_mem r⟩
  intro a
  exact (congrFun (r.classRatio_orbit s b compat hs.symm) a).trans (hc a)

theorem surjective (compat : Z.Compatible) (v : Z.FullVariation p) :
    Function.Surjective h.character := by
  obtain ⟨s, hs⟩ := v.relativeLabels
  intro χ
  let ξ := h.character ⟨_, C.rowOrbit_mem s⟩
  obtain ⟨r, hr⟩ := hs (χ * ξ⁻¹)
  have he : r.RelativeLabel b χ := by
    have k : r.RelativeLabel b (χ * ξ⁻¹ * ξ) := hr.mul (h.eval compat s)
    exact (inv_mul_cancel_right χ ξ) ▸ k
  exact ⟨⟨_, C.rowOrbit_mem r⟩, (h.eval compat r).eq_of_orbit he compat rfl⟩

/-- The relative character table of the target orbits. -/
def equiv (compat : Z.Compatible) (v : Z.FullVariation p) : ↥(O) ≃ X :=
  Equiv.ofBijective h.character ⟨h.injective, h.surjective compat v⟩

/-- For a torus centralizer, relative to `b`, these orbits are indexed by
components modulo the image of the fixed dual center. -/
def components (compat : Z.Compatible) (v : Z.FullVariation p) (hT : IsTorus (m).Z) :
    ↥(O) ≃ (LocalDuality.Components (torusAction F K (m).full) ⧸
      (m).centralImage Z.X.D.reductive hT) :=
  (h.equiv compat v).trans ((m).centralQuotient Z.X.D.reductive hT).toEquiv.symm

theorem equiv_iff (compat : Z.Compatible) (v : Z.FullVariation p) (r : Z.RowAt p) (χ : X) :
    h.equiv compat v ⟨_, C.rowOrbit_mem r⟩ = χ ↔ r.RelativeLabel b χ := by
  have he : ∀ o : ↥(O), h.equiv compat v o = h.character o := fun _ => rfl
  rw [he]
  exact ⟨fun e => e ▸ h.eval compat r,
    fun hr => (h.eval compat r).eq_of_orbit hr compat rfl⟩

include h in
theorem count (compat : Z.Compatible) (v : Z.FullVariation p) :
    (O).encard = ↑(Nat.card (m).ClassKernel) := by
  have := (m).finite_full
  have : NeZero (Monoid.exponent ↥(S)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity ↥(S) ℂ
  rw [Set.encard, ENat.card_congr ((h.equiv compat v).trans e.toEquiv),
    ENat.card_eq_coe_natCard, Nat.card_congr (Z.toClasses p)]

include h in
theorem regularFiber (R : RowLaws.{u}) (compat : Z.Compatible) (top : Z.TopExists)
    (v : Z.FullVariation p) (avoid : C.source p.val ∉ C.properClosure)
    (lifts : ∀ e z, C.target e z = C.source p.val →
      ∃ q : (Z.main e).N.rows (Z.upper e).E, (Z.upper e).E.project q.val.val = z) :
    Nonempty (C.RegularFiber (C.source p.val)) :=
  C.regularFiber_of_count R compat top p v avoid lifts (h.count compat v).le

end OrbitLabels
end ClassChart
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
