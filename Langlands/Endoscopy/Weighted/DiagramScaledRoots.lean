import Langlands.Endoscopy.Weighted.DiagramActionsProof
import Langlands.GroupScheme.Reductive.BasedAffineBorel

/-! # Root bijection and compatible bases from positive integral scales -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard GroupScheme.BasedBorelExponent

/-- A lattice map in the integral direction with positive scales on both
roots and coroots. The second system is exhausted by the indicated roots. -/
structure DiagramScaledRoots (M H : BasedDatum.{0,0,0}) where
  f : H.Y →ₗ[ℤ] M.Y
  q : M.I → H.I
  onto : Function.Surjective q
  m : M.I → ℕ
  pos : ∀ i, 0 < m i
  root : ∀ i y, M.datum.root' i (f y) = m i • H.datum.root' (q i) y
  coroot : ∀ i, f (H.datum.coroot (q i)) = m i • M.datum.coroot i

namespace DiagramScaledRoots
variable {M H : BasedDatum.{0,0,0}} (S : DiagramScaledRoots M H)

theorem injective : Function.Injective S.q := by
  intro i j h
  exact (DiagramActionsProof.coroot_reduced M (S.pos i) (S.pos j)
    (by rw [← S.coroot, ← S.coroot, h])).1

def equiv : M.I ≃ H.I := Equiv.ofBijective S.q ⟨S.injective, S.onto⟩

theorem coreflection (i : M.I) (y : H.Y) :
    S.f (H.datum.coreflection (S.q i) y) = M.datum.coreflection i (S.f y) := by
  rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, map_sub,
    map_zsmul, S.coroot, S.root, smul_comm, smul_assoc]

theorem reflection (i j : M.I) :
    S.q (M.datum.reflectionPerm i j) = H.datum.reflectionPerm (S.q i) (S.q j) := by
  obtain ⟨l, hl⟩ := S.onto (H.datum.reflectionPerm (S.q i) (S.q j))
  have he : S.m l • M.datum.coroot l = S.m j • M.datum.coroot (M.datum.reflectionPerm i j) := by
    rw [← S.coroot, hl, RootPairing.coroot_reflectionPerm, S.coreflection, S.coroot,
      map_nsmul, RootPairing.coroot_reflectionPerm]
  rw [← (DiagramActionsProof.coroot_reduced M (S.pos l) (S.pos j) he).1, hl]

private theorem simple_iff (D : BasedDatum.{0,0,0}) (i : D.I) :
    i ∈ D.simple ↔ D.base.IsPos i ∧ ∀ j, D.base.IsPos j → j ≠ i →
      D.base.IsPos (D.datum.reflectionPerm i j) := by
  constructor
  · exact fun hi => ⟨D.base.isPos_of_mem_support hi, fun _ hj h => hj.reflectionPerm hi h⟩
  · rintro ⟨hi, h⟩
    by_contra hn
    have hr : D.base.IsPos (D.datum.reflectionPerm i i) := by
      refine hi.induction_on_add (p := fun j => D.base.IsPos (D.datum.reflectionPerm i j))
        (fun j hj => h j (D.base.isPos_of_mem_support hj) (by rintro rfl; exact hn hj)) ?_
      intro j k l he hj hk
      apply hj.add (h k (D.base.isPos_of_mem_support hk) (by rintro rfl; exact hn hk))
      rw [RootPairing.root_reflectionPerm, he, map_add, RootPairing.root_reflectionPerm,
        RootPairing.root_reflectionPerm]
    let := D.datum.indexNeg
    change D.base.IsPos (-i) at hr
    rw [D.base.isPos_iff, D.base.height_reflectionPerm_self] at hr
    exact (not_lt_of_ge (neg_nonpos.mpr (D.base.isPos_iff.mp hi).le)) hr

variable (hc : ∀ i ∈ M.simple, H.base.IsPos (S.q i))
include hc

theorem positive (i : M.I) : M.base.IsPos i ↔ H.base.IsPos (S.q i) := by
  let := Fintype.ofFinite H.I
  let y := positiveCorootSum H.datum H.base
  have ht (j : M.I) : 0 < M.datum.root' j (S.f y) ↔ H.base.IsPos (S.q j) := by
    have hp : 0 < (S.m j : ℤ) := by exact_mod_cast S.pos j
    rw [S.root, nsmul_eq_mul, mul_pos_iff_of_pos_left hp]
    change 0 < H.datum.toLinearMap (H.datum.root _) (positiveCorootSum H.datum H.base) ↔ _
    rw [pairing_root_positiveCorootSum, mul_pos_iff_of_pos_left (by decide : (0 : ℤ) < 2)]
    rfl
  have hpos (j : M.I) (hj : M.base.IsPos j) : 0 < M.datum.root' j (S.f y) := by
    refine hj.induction_on_add (p := fun k => 0 < M.datum.root' k (S.f y))
      (fun k hk => (ht k).mpr (hc k hk)) ?_
    intro k l a he hk hl
    unfold RootPairing.root'
    rw [he, map_add, LinearMap.add_apply]
    exact add_pos hk ((ht l).mpr (hc l hl))
  refine ⟨fun hi => (ht i).mp (hpos i hi), fun hi => ?_⟩
  let := M.datum.indexNeg
  rcases RootPairing.Base.IsPos.or_neg M.base i with h | h
  · exact h
  · have he := hpos _ h
    unfold RootPairing.root' at he
    rw [RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, map_neg, LinearMap.neg_apply] at he
    exact (not_lt_of_ge (neg_nonpos.mpr ((ht i).mpr hi).le) he).elim

theorem based (i : M.I) : i ∈ M.simple ↔ S.equiv i ∈ H.simple := by
  change i ∈ M.simple ↔ S.q i ∈ H.simple
  rw [simple_iff M, simple_iff H, S.positive hc]
  refine and_congr_right fun _ => ⟨fun h k hk hne => ?_, fun h k hk hne => ?_⟩
  · obtain ⟨j, rfl⟩ := S.onto k
    rw [← S.reflection, ← S.positive hc]
    exact h j ((S.positive hc j).mpr hk) (fun he => hne (congrArg S.q he))
  · rw [S.positive hc, S.reflection]
    exact h _ ((S.positive hc k).mp hk) (fun he => hne (S.injective he))

end DiagramScaledRoots
end Langlands.Endoscopy.Weighted
