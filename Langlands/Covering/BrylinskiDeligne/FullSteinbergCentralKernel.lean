import Langlands.Covering.BrylinskiDeligne.FullSteinbergConjugation
import Langlands.GroupTheory.UniversalCentralExtension

/-!
# The torus defects of the full Steinberg group are central

For the integral Chevalley data of a reduced root datum with a base, the map from the full
Steinberg group (relations (A), (B) and (B′)) onto its torus-defect quotient (relation (C) added)
is a central extension. The torus word `h_α(a)` scales the root generator `x_β(u)` by
`a ^ ⟨β, α^∨⟩` (Steinberg, *Lectures on Chevalley Groups*, Chapter 6, Lemma 37(d)), so the torus
defect `h_α(a) h_α(c) h_α(ac)⁻¹` scales it by `a ^ n c ^ n (ac) ^ (-n) = 1`; a torus defect
therefore commutes with every root generator and is central. The kernel of the quotient map is
the normal closure of the torus defects. This is the first step of the proof of Steinberg's
Theorem 10 (Chapter 7, printed p. 50), for root systems that may be reducible.
-/

universe u

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} [Finite J] [P.IsReduced] (D : ChevalleyLieData P b) {k : Type u} [Field k]
  (M : D.toChevalleyData.ChevGroup k) [Module.Finite ℤ X] [Module.Free ℤ X]

namespace FullSteinbergGroup

/-- The Chevalley presentation data of the full Steinberg group. -/
local notation "SD" => chevalleySteinbergData D SteinbergRank.atLeastTwo

include M in
/-- Conjugation by the inverse of the torus word `h_α(a)` scales the root generator `x_β(u)` by
`a ^ (-⟨β, α^∨⟩)`. -/
theorem torusWord_inv_conj_rootGenerator (α β : J) (a : kˣ) (u : k) :
    (torusWord (SD) α a)⁻¹ * rootGenerator (SD) β u * torusWord (SD) α a =
      rootGenerator (SD) β ((((a ^ P.pairing β α)⁻¹ : kˣ) : k) * u) := by
  have he := torusWord_conj_rootGenerator D M α β a ((((a ^ P.pairing β α)⁻¹ : kˣ) : k) * u)
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at he
  rw [← he]
  group

include M in
/-- A torus defect commutes with every root generator. -/
theorem torusDefect_commute_rootGenerator (α : J) (a c : kˣ) (β : J) (u : k) :
    Commute (torusDefect (SD) α a c) (rootGenerator (SD) β u) := by
  have e : torusDefect (SD) α a c * rootGenerator (SD) β u * (torusDefect (SD) α a c)⁻¹ =
      rootGenerator (SD) β u := by
    have hd : torusDefect (SD) α a c =
        torusWord (SD) α a * torusWord (SD) α c * (torusWord (SD) α (a * c))⁻¹ := rfl
    have e1 : torusDefect (SD) α a c * rootGenerator (SD) β u * (torusDefect (SD) α a c)⁻¹ =
        torusWord (SD) α a * (torusWord (SD) α c * ((torusWord (SD) α (a * c))⁻¹ *
          rootGenerator (SD) β u * torusWord (SD) α (a * c)) * (torusWord (SD) α c)⁻¹) *
          (torusWord (SD) α a)⁻¹ := by
      rw [hd]
      group
    rw [e1, torusWord_inv_conj_rootGenerator D M, torusWord_conj_rootGenerator D M,
      torusWord_conj_rootGenerator D M, ← mul_assoc, ← mul_assoc, ← Units.val_mul,
      ← Units.val_mul, mul_zpow, mul_inv_cancel, Units.val_one, one_mul]
  rw [mul_inv_eq_iff_eq_mul] at e
  exact e

include M in
/-- Torus defects are central in the full Steinberg group. -/
theorem torusDefect_mem_center (α : J) (a c : kˣ) :
    torusDefect (SD) α a c ∈ Subgroup.center (FullSteinbergGroup k (SD)) := by
  have hle : (⊤ : Subgroup (FullSteinbergGroup k (SD))) ≤
      Subgroup.centralizer {torusDefect (SD) α a c} := by
    rw [← PresentedGroup.closure_range_of ((SD).fullSteinbergRelations (F := k)),
      Subgroup.closure_le]
    rintro _ ⟨⟨β, u⟩, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (torusDefect_commute_rootGenerator D M α a c β u).eq.symm
  rw [Subgroup.mem_center_iff]
  intro g
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle (Subgroup.mem_top g))

include M in
/-- The kernel of the map onto the full torus-defect quotient is central. -/
theorem ker_toTorusDefectQuotient_le_center :
    (toTorusDefectQuotient (F := k) (SD)).ker ≤ Subgroup.center (FullSteinbergGroup k (SD)) := by
  rw [ker_toTorusDefectQuotient]
  apply Subgroup.normalClosure_le_normal
  intro g hg
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hg
  obtain ⟨α, a, c, rfl⟩ := hg
  exact torusDefect_mem_center D M α a c

include M in
/-- The full Steinberg group is a central extension of its torus-defect quotient. -/
theorem isCentralExtension_toTorusDefectQuotient :
    IsCentralExtension (toTorusDefectQuotient (F := k) (SD)) :=
  ⟨toTorusDefectQuotient_surjective _, ker_toTorusDefectQuotient_le_center D M⟩

end FullSteinbergGroup

end Langlands.Covering.BrylinskiDeligne
