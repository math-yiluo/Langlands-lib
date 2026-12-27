import Langlands.Endoscopy.Weighted.ToralDatumAction
import Langlands.Endoscopy.LocalDuality.CameralCharacter

/-! # Characters of the integral cocharacter coinvariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralMonodromy
open Nonstandard CentralProjection LocalDuality Representation Multiplicative

variable {D : BasedDatum} {G H K : Type*} [Group G] [Group H] [Group K]
    (m : G →* D.datum.Aut)

/-- The full quotient of the geometric cocharacters by monodromy differences. -/
abbrev Classes := Coinvariants (LocalDuality.cocharacterAction m)

/-- Projection to the integral quotient. -/
abbrev project : D.Y →ₗ[ℤ] Classes m := Coinvariants.mk (LocalDuality.cocharacterAction m)

theorem project_surjective : Function.Surjective (project m) :=
  Coinvariants.mk_surjective _

/-- Fixedness under the dual action agrees with invariance for the covariant lattice action. -/
theorem mem_fixed_iff (κ : DualTorus D) :
    κ ∈ (originalSystem D m).fixed ↔ κ ∈ fixedDual (LocalDuality.cocharacterAction m) := by
  constructor
  · intro h g y
    have he := DFunLike.congr_fun (h g) (ofAdd ((m g).coweightEquiv.symm y))
    rw [dualAction_apply, LinearEquiv.apply_symm_apply] at he
    exact he.symm
  · intro h g
    apply MonoidHom.ext
    intro y
    have he := h g ((m g).coweightEquiv y.toAdd)
    change κ (ofAdd ((m g).coweightEquiv.symm ((m g).coweightEquiv y.toAdd))) = _ at he
    rw [LinearEquiv.symm_apply_apply] at he
    exact he.symm

/-- Pulling back along the projection identifies all characters with fixed dual points. -/
def characterEquiv : (Multiplicative (Classes m) →* ℂˣ) ≃* (originalSystem D m).fixed where
  toFun χ := ⟨χ.comp (project m).toAddMonoidHom.toMultiplicative,
    (mem_fixed_iff m _).mpr (fun g y => congrArg (fun z => χ (ofAdd z))
      (Coinvariants.mk_self_apply (LocalDuality.cocharacterAction m) g y))⟩
  invFun κ := onCoinvariants (LocalDuality.cocharacterAction m) ⟨κ.val, (mem_fixed_iff m _).mp κ.property⟩
  left_inv χ := by
    apply MonoidHom.ext
    intro z
    obtain ⟨y, hy⟩ := project_surjective m z.toAdd
    have hz : ofAdd (project m y) = z := congrArg ofAdd hy
    rw [← hz]
    rfl
  right_inv κ := by rfl
  map_mul' _ _ := rfl

theorem characterEquiv_apply (χ : Multiplicative (Classes m) →* ℂˣ) (y : D.Y) :
    (characterEquiv m χ).val (ofAdd y) = χ (ofAdd (project m y)) := rfl

theorem characterEquiv_symm_apply (κ : (originalSystem D m).fixed) (y : D.Y) :
    (characterEquiv m).symm κ (ofAdd (project m y)) = κ.val (ofAdd y) := rfl

/-- The subgroup fixing one dual torus element. -/
def dualStabilizer (κ : DualTorus D) : Subgroup D.datum.Aut where
  carrier := {a | dualAction D a κ = κ}
  one_mem' := by change dualAction D 1 κ = κ; rw [map_one]; rfl
  mul_mem' := by
    intro a b ha hb
    change dualAction D (a * b) κ = κ
    rw [map_mul, MulAut.mul_apply, show dualAction D b κ = κ from hb]
    exact ha
  inv_mem' := by
    intro a ha
    change dualAction D a⁻¹ κ = κ
    apply (dualAction D a).injective
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, show dualAction D a κ = κ from ha]
    rfl

theorem mem_fixed_iff_range (κ : DualTorus D) :
    κ ∈ (originalSystem D m).fixed ↔ m.range ≤ dualStabilizer κ := by
  constructor
  · rintro h a ⟨g, rfl⟩
    exact h g
  · exact fun h g => h ⟨g, rfl⟩

variable {m} {n : H →* D.datum.Aut} {p : K →* D.datum.Aut} (h : m.range ≤ n.range)

/-- Increasing the monodromy group induces a quotient on cocharacter classes. -/
def push : Classes m →ₗ[ℤ] Classes n := by
  refine Coinvariants.lift (LocalDuality.cocharacterAction m) (project n) ?_
  intro g
  obtain ⟨g', hg'⟩ := h (show m g ∈ m.range from ⟨g, rfl⟩)
  apply LinearMap.ext
  intro y
  change project n ((m g).coweightEquiv.symm y) = project n y
  rw [← hg']
  exact Coinvariants.mk_self_apply (LocalDuality.cocharacterAction n) g' y

theorem push_project (y : D.Y) : push h (project m y) = project n y := rfl

theorem push_surjective : Function.Surjective (push h) := by
  intro z
  obtain ⟨y, rfl⟩ := project_surjective n z
  exact ⟨project m y, rfl⟩

theorem push_trans (k : n.range ≤ p.range) (z : Classes m) :
    push k (push h z) = push (h.trans k) z := by
  obtain ⟨y, rfl⟩ := project_surjective m z
  rfl

include h in
theorem fixed_antitone : (originalSystem D n).fixed ≤ (originalSystem D m).fixed := by
  intro κ hκ
  rw [mem_fixed_iff_range] at hκ ⊢
  exact h.trans hκ

/-- Restriction of fixed points is the dual of the quotient map. -/
theorem characterEquiv_push (χ : Multiplicative (Classes n) →* ℂˣ) :
    characterEquiv m (χ.comp (push h).toAddMonoidHom.toMultiplicative) =
      Subgroup.inclusion (fixed_antitone h) (characterEquiv n χ) := rfl

end Langlands.Endoscopy.Weighted.ToralMonodromy
