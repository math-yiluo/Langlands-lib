import Langlands.Endoscopy.CoTempered.ComponentLeviCell

/-! # Comparing repeated occurrences of a stable cell -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support.StableCell
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric
universe g i r u v l

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} {C : IndexTwo.TerminalData D ι} {s t : Finset ι} {Q : Subgroup H}
    {w : H} (c : StableCell C s Q w) (d : StableCell C t Q w)
    {L : Type l} [Group L] (p : Q →* L) (U : Subgroup L)
    {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) w)
    (kR : R ≤ C.P t)
    (kJ : ∀ x : C.P t, x.val ∈ R ↔ (C.dec t).projection x ∈ orbitStabilizer Q (C.M t) w)

theorem translation_eq : c.y = d.y :=
  Subtype.ext (mul_right_cancel (c.hy.symm.trans d.hy))

variable [T2Space H]

/-- The two occurrences have a common source radical, equal relative Haar
characters and the same projected action modulo the source radical. -/
structure Agrees : Prop where
  left : (c.radicalMap p).range = U
  right : (d.radicalMap p).range = U
  factor : ∀ x, c.ratio hR hJ x = d.ratio kR kJ x
  point : ∀ x, p (sourcePoint hR hJ x) * (p (sourcePoint kR kJ x))⁻¹ ∈ U

variable {c d p U hR hJ kR kJ} (a : Agrees c d p U hR hJ kR kJ)
    (σ : Induction.SmoothRep.{0,g,r} ℂ Q) (χ : L →* ℂˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ L V)
    (e : σ.obj.ρ.Equiv ((twist χ ρ).comp p)) (hχ : U ≤ χ.ker)

namespace Agrees

private theorem same_value {a b : L} (h : a * b⁻¹ ∈ U) (v : V) :
    Jacquet.Localization.mk ρ U 1 (ρ a v) = Jacquet.Localization.mk ρ U 1 (ρ b v) := by
  have h' := Jacquet.Localization.mk_apply_subgroup ρ U 1 ⟨a * b⁻¹, h⟩ (ρ b v)
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right,
    MonoidHom.one_apply, Units.val_one, one_smul] using h'

local notation "E₁" => c.sourceEquiv σ p χ ρ e U a.left hχ
local notation "E₂" => d.sourceEquiv σ p χ ρ e U a.right hχ

include a hχ in
private theorem same_action (x : R) (v : σ.obj) :
    E₁ (c.refined σ hR hJ x (c.classOf σ v)) =
    E₂ (d.refined σ kR kJ x (d.classOf σ v)) := by
  have hx : χ (p (sourcePoint hR hJ x)) = χ (p (sourcePoint kR kJ x)) := by
    have h : χ (p (sourcePoint hR hJ x) * (p (sourcePoint kR kJ x))⁻¹) = 1 := hχ (a.point x)
    rwa [map_mul, map_inv, mul_inv_eq_one] at h
  rw [c.sourceEquiv_action, d.sourceEquiv_action, a.factor x, hx, same_value ρ (a.point x)]

private def through {K : Type g} [Group K] {W : Type r} {X Y : Type r}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {Z : Type v} [AddCommGroup Z] [Module ℂ Z]
    (τ : Representation ℂ K X) (ξ : Representation ℂ K Y)
    (f : X ≃ₗ[ℂ] Z) (g : Y ≃ₗ[ℂ] Z) (q : W → X) (q' : W → Y)
    (hq : Function.Surjective q) (he : ∀ v, f (q v) = g (q' v))
    (ha : ∀ x v, f (τ x (q v)) = g (ξ x (q' v))) : τ.Equiv ξ where
  toLinearEquiv := f.trans g.symm
  isIntertwining' x := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := hq z
    change g.symm (f (τ x (q v))) = ξ x (g.symm (f (q v)))
    rw [ha, he, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Change of occurrence on the inducing coefficient. -/
def equiv : (c.refined σ hR hJ).Equiv (d.refined σ kR kJ) :=
  through (c.refined σ hR hJ) (d.refined σ kR kJ) E₁ E₂ (c.classOf σ) (d.classOf σ)
    (Representation.Coinvariants.mk_surjective ((c.restricted σ).comp c.diagram.onIntersection))
    (fun _ => rfl) (a.same_action σ χ ρ e hχ)

theorem equiv_class (v : σ.obj) :
    a.equiv σ χ ρ e hχ (c.classOf σ v) = d.classOf σ v :=
  (E₂).symm_apply_apply (d.classOf σ v)

include a e hχ in
/-- The outside operator agrees as well, so the two occurrences admit the
same direct presentation. -/
theorem presented (B : Module.End ℂ σ.obj)
    (hB : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (c.hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    {F : Piece.{g,u} H} (m : Presented D R (d.refined σ kR kJ) (d.operator σ B hB) F) :
    Presented D R (c.refined σ hR hJ) (c.operator σ B hB) F := by
  refine c.presented_of_coefficient σ B hB hR hJ m (a.equiv σ χ ρ e hχ) ?_
  intro v
  rw [a.equiv_class, a.equiv_class, d.operator_mk, c.translation_eq d]

end Agrees
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support.StableCell
