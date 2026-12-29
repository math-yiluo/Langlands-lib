import Langlands.Endoscopy.Rigid.Global.PlusDescent
import Langlands.Endoscopy.Rigid.Global.ReductiveNorm
import Langlands.Endoscopy.Rigid.Global.DualTorusLift

/-! # Integral coordinates on a finite central quotient of a maximal torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup PlusDescent DualTorusLift
open scoped _root_.CategoryTheory.MonObj

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

namespace CompatibleChoices

variable {F : Type u} [Field F] [CharZero F] {X : ReductiveObject F}
  (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q)

local notation "K" => AlgebraicClosure F
local notation "q" => latticeMap («K» := K) a.torusMap

include h in
theorem lattice_injective : Function.Injective q := by
  let B := CommGroupScheme.baseChange (algebraBaseMap F K)
  have : IsFinite (CommGroupScheme.groupHom (B.map a.torusMap)).hom.hom.left := by
    have := h.isCentralIsogeny.isFinite
    exact MorphismProperty.of_isPullback
      (baseChange_map_isPullback (algebraBaseMap F K) (CommGroupScheme.groupHom a.torusMap)).flip
      (isFinite_torusRestriction a.source.isMaximal.2.1 a.target.isMaximal.2.1 X.q a.torusMap a.comm)
  exact cocharacterMapInt_injective_of_isFinite (B.map a.torusMap)

include h in
/-- Lift one common multiple on the fundamental groups, then lift the
remaining coroot before taking the sum. -/
theorem lattice_multiple : ∃ n : ℕ, 0 < n ∧ ∀ y, ∃ x, q x = (n : ℤ) • y := by
  obtain ⟨m, hm, he⟩ := reductive_common_multiple h
  have hl (y : a.target.lattice K) : ∃ x, q x = m • y := by
    obtain ⟨z, hz⟩ := he (project K h.reductive_bar a.target y)
    obtain ⟨x, rfl⟩ := project_surjective h.reductive a.source z
    have hd : m • y - q x ∈ a.target.corootImage K := by
      rw [← project_zero_iff h.reductive_bar, map_sub, map_smul, project_map h a, hz, sub_self]
    obtain ⟨w, _, hw⟩ := lift_coroot h a _ hd
    exact ⟨w + x, by rw [map_add, hw, sub_add_cancel]⟩
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hl y
  rcases le_total 0 m with h₀ | h₀
  · exact ⟨x, by rw [Int.natCast_natAbs, abs_of_nonneg h₀, hx]⟩
  · exact ⟨-x, by rw [Int.natCast_natAbs, abs_of_nonpos h₀, neg_smul, map_neg, hx]⟩

end CompatibleChoices

namespace QuotientCoordinates

variable {S : Type u} {T : Type v} {B : Type w}
  [AddCommGroup S] [AddCommGroup T] [AddCommGroup B]
  (q : S →ₗ[ℤ] T) (f : S →ₗ[ℤ] B)

/-- The divisibility condition for `f` to extend to the quotient torus
lattice. It tests the kernel of `q` modulo each positive integer. -/
def Integral : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x y, q x = (n : ℤ) • y → ∃ b, f x = (n : ℤ) • b

theorem integral_of_extension (g : T →ₗ[ℤ] B) (hg : ∀ x, g (q x) = f x) : Integral q f := by
  intro n _ x y hxy
  exact ⟨g y, by rw [← hg, hxy, map_smul]⟩

/-- The extension is forced by division by a common multiple of the
cokernel. No choice of roots in the complex dual torus is made. -/
theorem existsUnique_extension [Module.IsTorsionFree ℤ B] (hi : Function.Injective q)
    (hm : ∃ n : ℕ, 0 < n ∧ ∀ y, ∃ x, q x = (n : ℤ) • y) (hf : Integral q f) :
    ∃! g : T →ₗ[ℤ] B, ∀ x, g (q x) = f x := by
  obtain ⟨n, hn, he⟩ := hm
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  choose s hs using he
  choose d hd using fun y => hf n hn (s y) y (hs y)
  let g : T →ₗ[ℤ] B :=
    { toFun := d
      map_add' := by
        intro y z
        have h : s (y + z) = s y + s z := hi (by rw [hs, map_add, hs, hs, smul_add])
        apply smul_right_injective B hn'
        change (n : ℤ) • d (y + z) = (n : ℤ) • (d y + d z)
        rw [smul_add, ← hd, ← hd, ← hd, h, map_add]
      map_smul' := by
        intro r y
        have h : s (r • y) = r • s y := hi (by rw [hs, map_smul, hs, smul_comm])
        apply smul_right_injective B hn'
        change (n : ℤ) • d (r • y) = (n : ℤ) • r • d y
        rw [smul_comm (n : ℤ) r, ← hd, ← hd, h, map_smul] }
  refine ⟨g, fun x => ?_, fun g' hg' => LinearMap.ext fun y => ?_⟩
  · have h : s (q x) = (n : ℤ) • x := hi (by rw [hs, map_smul])
    apply smul_right_injective B hn'
    change (n : ℤ) • d (q x) = _
    rw [← hd, h, map_smul]
  · apply smul_right_injective B hn'
    change (n : ℤ) • g' y = (n : ℤ) • d y
    rw [← map_smul, ← hs, hg', hd]

variable {Y : Type*} {A : Type*} [AddCommGroup Y] [AddCommGroup A]
  (R : Submodule ℤ Y) (p : Y →ₗ[ℤ] A) (e : S →ₗ[ℤ] Y)

theorem integral_joint (hp : Integral q (p.comp e))
    (hr : Integral q ((freeProjection R).comp e)) :
    Integral q ((joint R p).comp e) := by
  intro n hn x y he
  obtain ⟨a, ha⟩ := hp n hn x y he
  obtain ⟨b, hb⟩ := hr n hn x y he
  exact ⟨(a, b), Prod.ext ha hb⟩

/-- The unique pair of coordinates on the quotient torus for the given
comparison `e` on the ordinary torus. -/
theorem existsUnique_joint [Module.IsTorsionFree ℤ A] (hi : Function.Injective q)
    (hm : ∃ n : ℕ, 0 < n ∧ ∀ y, ∃ x, q x = (n : ℤ) • y)
    (hp : Integral q (p.comp e)) (hr : Integral q ((freeProjection R).comp e)) :
    ∃! g : T →ₗ[ℤ] A × FreePart R, ∀ x, g (q x) = joint R p (e x) :=
  existsUnique_extension _ _ hi hm (integral_joint q R p e hp hr)

end QuotientCoordinates

end Langlands.Endoscopy.Rigid.Global
