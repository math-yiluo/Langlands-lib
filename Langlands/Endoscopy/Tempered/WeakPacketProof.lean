import Langlands.Endoscopy.Tempered.WeakPacket
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Field.ZMod

/-! # Component identification and simultaneous realization of packet characters -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

universe i s t v l j
namespace Signs
variable {I : Type i} [Fintype I] {D : Signs I}

/-- Two projections impose the same scalar relations inside the determinant kernel. -/
theorem identifies (G : D.Presentation.{i,s}) (U : D.Presentation.{i,t}) :
    D.Identifies G U := by
  have hk : LinearMap.ker G.project = LinearMap.ker U.project := by
    ext x
    exact (G.zero x).trans (U.zero x).symm
  let f := (G.project.quotKerEquivOfSurjective G.onto).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (U.project.quotKerEquivOfSurjective U.onto))
  have hf (x) : f (G.project x) = U.project x := by simp [f]
  refine ⟨f, hf, ?_⟩
  intro g hg
  ext y
  obtain ⟨x,rfl⟩ := G.onto y
  exact (hg x).trans (hf x).symm

namespace Repetition
variable {G : D.Presentation.{i,s}} {V : Type v}
    {P : V → RealPacket.{i,s,l,j} G} (R : Repetition P)

private theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  revert b
  decide

/-- The common kernel after local central quotients still consists of scalar signs. -/
theorem joint_kernel (x : D.raw)
    (h : ∀ v ∈ R.base, (P v).restrict (G.project x) = 0) : G.project x = 0 := by
  have hz (i : I) (hi : D.z i = 0) : x.val i = 0 := by
    by_cases ha : D.Active i
    · obtain ⟨v,hv,hr⟩ := R.single i ha
      obtain ⟨c,hc⟩ := R.scalar v hv x (h v hv)
      simpa [hi] using hc _ hr
    · exact x.property.1 i ha
  have he (i j : I) (hi : D.z i = 1) (hj : D.z j = 1) : x.val i = x.val j := by
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨v,hv,hr⟩ := R.pair i j hij hi hj
    obtain ⟨c,hc⟩ := R.scalar v hv x (h v hv)
    rcases hr with ⟨ri,rj⟩ | rij
    · simpa [hi,hj] using (show ∑ k ∈ ({i} : Finset I), x.val k =
          ∑ k ∈ ({j} : Finset I), x.val k by rw [hc _ ri, hc _ rj]; simp [hi,hj])
    · have hsum : x.val i + x.val j = 0 := by
        simpa [hij, hi, hj, show (1 : Bit) + 1 = 0 by decide] using hc _ rij
      exact (add_eq_zero_iff_eq_neg.mp hsum).trans (CharTwo.neg_eq _)
  apply (G.zero x).mpr
  by_cases ha : ∃ i, D.z i = 1
  · obtain ⟨j,hj⟩ := ha
    refine ⟨x.val j, fun i => ?_⟩
    rcases bit_cases (D.z i) with hi|hi
    · rw [hz i hi, hi, mul_zero]
    · rw [he i j hi hj, hi, mul_one]
  · refine ⟨0, fun i => ?_⟩
    rw [zero_mul]
    exact hz i ((bit_cases _).resolve_right (fun hi => ha ⟨i,hi⟩))

/-- One coordinate for each available packet label at a base place. -/
abbrev Index := Σ v : ↥R.base, (P v.val).members

def evaluate : G.S →ₗ[Bit] (R.Index → Bit) :=
  LinearMap.pi fun b => (P b.1.val).pull b.2

theorem evaluate_injective : Function.Injective R.evaluate := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := G.onto y
  apply R.joint_kernel
  intro v hv
  by_contra hn
  obtain ⟨a,ha⟩ := R.separates v hv _ hn
  exact ha (congrFun hy (⟨⟨v,hv⟩,a⟩ : R.Index))

/-- Expand an extension of the desired character along the coordinate vectors. -/
theorem coefficients (χ : Module.Dual Bit G.S) :
    ∃ c : R.Index → Bit, ∑ b : R.Index, c b • (P b.1.val).pull b.2 = χ := by
  obtain ⟨f,hf⟩ := LinearMap.dualMap_surjective_of_injective (f := R.evaluate) R.evaluate_injective χ
  refine ⟨fun b => f (Packet.e b), ?_⟩
  ext x
  have hexp : R.evaluate x = ∑ b : R.Index, R.evaluate x b • Packet.e b := by
    funext b
    simp [Finset.sum_apply, Packet.e]
  have hf' : f (R.evaluate x) = χ x := DFunLike.congr_fun hf x
  rw [← hf', hexp, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  exact mul_comm _ _

/-- Place the selected labels at distinct copies, and use a trivial pullback elsewhere. -/
theorem covers [Fintype V] (R : Repetition P) : Covers P := by
  intro χ
  obtain ⟨c,hc⟩ := R.coefficients χ
  let w : V → Module.Dual Bit G.S :=
    Function.extend R.copy (fun b => c b • (P b.1.val).pull b.2) (fun _ => 0)
  have hw (b : R.Index) : w (R.copy b) = c b • (P b.1.val).pull b.2 :=
    R.copy.injective.extend_apply _ _ _
  have hoff (v) (hv : v ∉ Set.range R.copy) : w v = 0 :=
    Function.extend_apply' _ _ _ hv
  have hreal (v) : ∃ a, (P v).pull a = w v := by
    by_cases hv : v ∈ Set.range R.copy
    · obtain ⟨b,rfl⟩ := hv
      rw [hw]
      rcases bit_cases (c b) with h|h
      · rw [h, zero_smul]
        exact R.trivial _
      · rw [h, one_smul]
        exact R.same b
    · rw [hoff _ hv]
      exact R.trivial v
  choose a ha using hreal
  refine ⟨a, ?_⟩
  simp only [ha]
  exact (Fintype.sum_of_injective R.copy R.copy.injective _ w hoff
    (fun b => (hw b).symm)).symm.trans hc

end Repetition
end Signs

theorem weakPacket : WeakPacketStatement.{i,s,t,v,l,j} := by
  intro I _ D G U
  refine ⟨Signs.identifies G U, ?_⟩
  rintro V _ P ⟨R⟩
  exact R.covers

end Langlands.Endoscopy.Tempered.WeakGlobalization
