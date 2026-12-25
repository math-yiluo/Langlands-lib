import Langlands.Endoscopy.Classification.LateComparison
import Langlands.Endoscopy.Classification.IdentityUnitaryProof
import Langlands.Endoscopy.Classification.LateExtractionProof

/-! # Recovering the unsigned trace of the given table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket
open scoped Classical

universe u v w i g r o a e j z b

namespace Late

theorem orbitCount_ne_zero {E : Type e} [Field E] [NumberField E]
    [CompactSpace (AdeleQuotient E)] {c : E ≃+* E} (s : Blocks c) (k : ECR.Kind) :
    (orbitCount s k : ℂ) ≠ 0 := by
  cases k <;> simp only [orbitCount, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true]
  exact Nat.cast_ne_zero.mpr (Nat.card_pos.ne')

end Late

namespace PacketTable.Transfers.Fibre
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (F : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x)

theorem at_origin (he : D.ECR2 x) (h : F.Matched) (f : (B.group x).IdentityTest) :
    F.R.distinguished 0 f = B.arthurTrace x f := by
  obtain ⟨n, c, p, q, hq, hp, h0⟩ := h f
  have hs (l) : B.S.Support (B.P x) (B.P x).sArthur (p l).val := by
    have hm : (B.P x).sArthur ∈ (B.P x).family.plus := (B.P x).det_sArthur
    exact fun _ => ⟨fun _ => (p l).property, fun h => (h hm).elim⟩
  have ht (l) := he _ _ (hs l) _ (hq l)
  rw [h0]
  simp only [ht, arthurTrace, ECR.Spectrum.distribution, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [hp ((B.packet x).label t)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem extract (he : D.ECR2 x) (h : F.Earlier) : F.Extracted := by
  have hc := F.R.coefficients_of_compared h.independent h.selected h.compared h.proper
  exact ⟨hc, fun f => by rw [F.R.unsigned_of_coefficients hc f, F.at_origin he h.matched]⟩

theorem main_mem (h : F.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b}) (ξ : F.dual) :
    (fun f => F.R.main f (F.R.chosen ξ)) ∈ (B.group x).UnitarySpan.{g,r} := by
  obtain ⟨n, π, w, -, hπ⟩ := h ξ
  let d (l : Fin n) (f : (B.group x).IdentityTest) := (B.group x).theta (π l).label f.val
  have hd (l : Fin n) : d l ∈ (B.group x).UnitarySpan.{g,r} := by
    let _ := (π l).add
    let _ := (π l).mod
    have ha : IsUnitarizable (π l).action := ⟨(π l).form⟩
    exact Submodule.subset_span ⟨(B.group x).model (π l).label, (π l).label.property,
      (π l).label.val.exists_eq.choose_spec.1,
      ha.of_injective (π l).inclusion (π l).inj, rfl⟩
  have he : (fun f => F.R.main f (F.R.chosen ξ)) = ∑ l, (w l : ℂ) • d l := by
    funext f
    simp only [hπ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d]
  rw [he]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hd l)

theorem unitary_members (hx : 0 < x.G.degree) (h : F.Extracted)
    (hd : F.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b}) : B.UnitaryMembers x := by
  apply (B.arthurTrace_mem_iff x hx).mp
  have hs := Submodule.sum_mem (B.group x).UnitarySpan.{g,r}
    (t := Finset.univ) (fun ξ _ => F.main_mem hd ξ)
  have he : (∑ ξ : F.dual, fun f => F.R.main f (F.R.chosen ξ)) =
      (Late.orbitCount F.blocks x.G.kind : ℂ) • B.arthurTrace x := by
    funext f
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.2 f
  rw [he] at hs
  exact (Submodule.smul_mem_iff _ (Late.orbitCount_ne_zero F.blocks x.G.kind)).mp hs

end PacketTable.Transfers.Fibre

theorem lateComparison : LateComparisonStatement.{u,v,w,i,g,r,o,a,e,j,z,b} := by
  intro W _ _ K B D x F
  exact ⟨F.extract, F.unitary_members⟩

end Langlands.Endoscopy.Classification
