import Langlands.Endoscopy.SimultaneousTransfer.RowDiagrams
import Langlands.Endoscopy.SimultaneousTransfer.WeilDual

/-! `AtCycle` requires row diagrams witnessed by a geometric datum with the
torus correspondence. This existence condition passes to `CycleLabel` and
the set `cycleLabels` through the witness for the cycle. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LocalDuality Principal Weighted
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "K" => AlgebraicClosure F

namespace DualChange
variable {A : CommGroupScheme (Spec (CommRingCat.of F))} (D : DualChange A)

/-- Adjoint maps from a relative pairing term to the complex of a dual
cycle. Both representatives may differ by boundaries. -/
def Evaluates (t : PairingTerm F) (a : TorusH1 F K A) : Prop :=
  ∃ (p : t.X.Map D.X) (i : D.Y.Map t.Y),
    TorusComplex.Natural p i t.pairing D.P ∧
    (∃ (c : TwistedConjugacy.Cocycle (GaloisSide F) (affinePoints A.toGrp (CommAlgCat.of F K)))
      (hc : IsLocallyConstant c.val), lcClass c hc = a ∧
      ∃ u, p.push t.geometric = D.j.push c * D.X.boundary u) ∧
    ∃ v, t.dual = i.push D.z * t.Y.boundary v

variable {D}

theorem Evaluates.delta {t : PairingTerm F} {a : TorusH1 F K A} (h : D.Evaluates t a) :
    t.deltaImp = (D.character a)⁻¹ := by
  obtain ⟨p, i, hn, ⟨c, hc, rfl, u, hu⟩, v, hv⟩ := h
  have he := hn t.geometric D.z t.geometric_cycle D.cycle
  rw [hu, D.P.change_left _ _ _ (D.j.cycle c hc) D.cycle (hu ▸ p.cycle t.geometric_cycle),
    ← D.j.character_class D.P D.cycle c hc] at he
  unfold PairingTerm.deltaImp
  rw [hv, t.pairing.change_right _ _ _ t.geometric_cycle (i.cycle D.cycle)
    (hv ▸ t.dual_cycle), he]
  rfl
end DualChange

namespace LocalFamily
variable [CharZero F] {Z : LocalFamily.{u,w} F} {p : Regular Z.X.α}
local notation "m" => Z.X.D.model p
local notation "H" => TorusH1 F K (RegularModel.full (m))

/-- The rational classes in the geometric class at a regular point, as a subgroup. -/
abbrev rationalClasses (Z : LocalFamily.{u,w} F) (p : Regular Z.X.α) :=
  (Z.X.D.model p).classSubgroup Z.X.D.reductive
    ((Z.X.D.model p).throughTorus Z.X.D.reductive Z.X.D.finiteOrder)

local notation "S" => Z.rationalClasses p
def toClasses (Z : LocalFamily.{u,w} F) (p : Regular Z.X.α) :
    (Z.X.D.model p).ClassKernel ≃ ↥(Z.rationalClasses p) :=
  (Z.X.D.model p).subgroupEquiv Z.X.D.reductive
    ((Z.X.D.model p).throughTorus Z.X.D.reductive Z.X.D.finiteOrder)
local notation "eK" => toClasses Z p

namespace RowAt
variable (r : Z.RowAt p)

/-- Realize all pairing terms relative to the anchor by one dual cycle.
The coefficient map is fixed as the source ranges over its rational classes. -/
def AtCycle {A : CommGroupScheme (Spec (CommRingCat.of F))} (D : DualChange A)
    (f : H →* TorusH1 F K A) : Prop :=
  (Z.main r.index.1).HasRowDiagrams ∧
  ∀ (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber r.index) (a : (m).ClassKernel),
    (m).RepresentsClass q.val a → D.Evaluates (r.cycle q hq) (f a.val)

/-- Positive pairing character restricted to the group of rational classes. -/
def CycleLabel (χ : ↥(S) →* ℂˣ) : Prop :=
  ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (D : DualChange A)
    (f : H →* TorusH1 F K A), r.AtCycle D f ∧ (D.character.comp f).comp (S).subtype = χ

variable {r} {b : Z.RowAt p}

theorem AtCycle.label {A : CommGroupScheme (Spec (CommRingCat.of F))} {D : DualChange A}
    {f : H →* TorusH1 F K A} (h : r.AtCycle D f) :
    r.CycleLabel ((D.character.comp f).comp (S).subtype) := ⟨_, _, _, h, rfl⟩

theorem AtCycle.tate {A : CommGroupScheme (Spec (CommRingCat.of F))} {D : DualChange A}
    {f : H →* TorusH1 F K A} (h : r.AtCycle D f) (hA : IsTorus A.toGrp)
    (Q : WeilProjection A D.Y) (hQ : Q.Adjoint hA D.j D.P) :
    r.CycleLabel (((descendedTate F K A hA (Q.point hA D.cycle)).comp f).comp (S).subtype) := by
  rw [← Q.character hA D.j D.P D.cycle hQ]
  exact h.label

theorem CycleLabel.eval {χ : ↥(Z.rationalClasses p) →* ℂˣ} (h : r.CycleLabel χ) {q : Regular Z.X.α}
    (hq : q.val ∈ Z.fiber r.index) {a : (m).ClassKernel} (ha : (m).RepresentsClass q.val a) :
    r.roots q hq = 1 ∧ (r.cycle q hq).deltaImp = (χ ((eK) a))⁻¹ := by
  obtain ⟨A, D, f, ⟨hd, hc⟩, rfl⟩ := h
  exact ⟨roots_one hd q hq, (hc q hq a ha).delta⟩

private theorem exists_rep (b : Z.RowAt p) (a : (m).ClassKernel) :
    ∃ q : Regular Z.X.α, q.val ∈ Z.fiber b.index ∧ (m).RepresentsClass q.val a := by
  let R := Z.representatives b.index
  obtain ⟨i, rfl⟩ := (R.classEquiv (m) b.mem).surjective a
  exact ⟨i.val, R.classes.mem i, R.classEquiv_spec (m) b.mem i⟩

theorem CycleLabel.byCharacter_iff {χ ξ : ↥(Z.rationalClasses p) →* ℂˣ}
    (hr : r.CycleLabel χ) (hb : b.CycleLabel ξ) (ψ : H →* ℂˣ) :
    r.ByCharacter b ψ ↔ ξ = χ * ψ.comp (S).subtype := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := (eK).surjective x
    obtain ⟨q, hq, ha⟩ := exists_rep b a
    have he := (h q hq a ha).2
    rw [(hr.eval _ ha).2, (hb.eval hq ha).2] at he
    change ξ ((eK) a) = χ ((eK) a) * ψ a.val
    exact inv_mul_eq_iff_eq_mul.mp (eq_mul_inv_iff_mul_eq.mp he)
  · intro hv q hq a ha
    have hh := hr.eval ((r.same b).symm ▸ hq) ha
    have hk := hb.eval hq ha
    refine ⟨hh.1.trans hk.1.symm, ?_⟩
    rw [hh.2, hk.2, hv]
    change _ = ψ a.val * (χ ((eK) a) * ψ a.val)⁻¹
    rw [mul_comm (χ _), mul_inv, mul_inv_cancel_left]

theorem CycleLabel.unique {χ ξ : ↥(Z.rationalClasses p) →* ℂˣ}
    (h : r.CycleLabel χ) (h' : r.CycleLabel ξ) : χ = ξ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := (eK).surjective x
  obtain ⟨q, hq, ha⟩ := exists_rep r a
  exact inv_injective ((h.eval hq ha).2.symm.trans (h'.eval hq ha).2)

end RowAt

/-- Distinct restrictions of the positive cycle characters to the rational classes. -/
def cycleLabels (Z : LocalFamily.{u,w} F) (p : Regular Z.X.α) :
    Set (↥(Z.rationalClasses p) →* ℂˣ) := {χ | ∃ r : Z.RowAt p, r.CycleLabel χ}

theorem fullVariation_of_labels (h : Z.cycleLabels p = Set.univ) : Z.FullVariation p := by
  have all (χ : ↥(S) →* ℂˣ) : ∃ b : Z.RowAt p, b.CycleLabel χ :=
    show χ ∈ Z.cycleLabels p from h.symm ▸ Set.mem_univ _
  obtain ⟨b, hb⟩ := all 1
  refine ⟨b, fun ψ => ?_⟩
  obtain ⟨r, hr⟩ := all (ψ.comp (S).subtype)⁻¹
  exact ⟨r, (hr.byCharacter_iff hb ψ).mpr (inv_mul_cancel (ψ.comp (S).subtype)).symm⟩

theorem fullVariation_iff_labels (h : ∀ r : Z.RowAt p, ∃ χ, r.CycleLabel χ) :
    Z.FullVariation p ↔ Z.cycleLabels p = Set.univ := by
  refine ⟨?_, fullVariation_of_labels⟩
  rintro ⟨b, hb⟩
  obtain ⟨ξ, hξ⟩ := h b
  refine Set.eq_univ_of_forall fun χ => ?_
  obtain ⟨ψ, hψ⟩ := (m).extend_character Z.X.D.reductive
    ((m).throughTorus Z.X.D.reductive Z.X.D.finiteOrder) (χ⁻¹ * ξ)
  obtain ⟨r, hr⟩ := hb ψ
  obtain ⟨θ, hθ⟩ := h r
  have he := (hθ.byCharacter_iff hξ ψ).mp hr
  have hp : ψ.comp (S).subtype = χ⁻¹ * ξ := MonoidHom.ext hψ
  rw [hp, ← mul_assoc θ χ⁻¹ ξ] at he
  have hd : θ * χ⁻¹ = 1 := mul_right_cancel (he.symm.trans (one_mul ξ).symm)
  have ht : θ = χ := by
    have heq := congrArg (fun y => y * χ) hd
    change θ * χ⁻¹ * χ = 1 * χ at heq
    rwa [inv_mul_cancel_right θ χ, one_mul χ] at heq
  exact ⟨r, ht ▸ hθ⟩

theorem cycleLabels_eq_univ_iff :
    Z.cycleLabels p = Set.univ ↔ (Z.cycleLabels p).ncard = Nat.card (m).ClassKernel := by
  have := (m).finite_full
  have : NeZero (Monoid.exponent ↥(S)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity ↥(S) ℂ
  have : Finite (↥(S) →* ℂˣ) := Finite.of_injective e e.injective
  rw [Nat.card_congr (eK), ← Nat.card_congr e.toEquiv]
  constructor
  · exact fun h => h.symm ▸ Set.ncard_univ _
  · intro h
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ, h])

theorem fullVariation_iff_count (h : ∀ r : Z.RowAt p, ∃ χ, r.CycleLabel χ) :
    Z.FullVariation p ↔ (Z.cycleLabels p).ncard = Nat.card (m).ClassKernel :=
  (fullVariation_iff_labels h).trans cycleLabels_eq_univ_iff

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
