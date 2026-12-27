import Langlands.Endoscopy.Classification.ResidualLeviOrbits
import Langlands.Endoscopy.Classification.LocalReferenceImage

/-! # Sums of pairs in the two principal images -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts
open HarmonicAnalysis Packet CoTempered CoTempered.OrderedResidual
open scoped Classical
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {s : A (B.P x).I} (Y : D.OrderedCuts x s)

/-- Only the factors in the chosen sum need admit principal preimages. -/
def PrincipalSum (f : B.S.Test (B.P x).group) : Prop :=
  ∃ (n : ℕ) (h : Fin n → (D.E x s).Tests),
    Y.sourceVector f = ∑ j, Y.targetVector (h j) ∧
    ∀ j, (D.choice x s).pos.PrincipalImage D (h j).1 ∧
      (D.choice x s).neg.PrincipalImage D (h j).2

namespace PrincipalSum
variable {Y} {f k : SchwartzBruhat (B.group x).X}

theorem add (hf : Y.PrincipalSum f) (hk : Y.PrincipalSum k) : Y.PrincipalSum (f + k) := by
  obtain ⟨n,t,ht,pt⟩ := hf
  obtain ⟨m,w,hw,pw⟩ := hk
  refine ⟨n+m, Fin.append t w, ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← ht, ← hw]
    exact funext fun δ => map_add (source Y δ) f k
  · intro j
    induction j using Fin.addCases with
    | left i => simpa only [Fin.append_left] using pt i
    | right i => simpa only [Fin.append_right] using pw i

theorem of_overlap (hY : Y.Realizes) (hf : D.OverlapTest x s f) : Y.PrincipalSum f := by
  obtain ⟨hs,t,ht,hp,hn⟩ := hf
  refine ⟨1,fun _ => t,?_,fun _ => ⟨hp,hn⟩⟩
  rw [Fin.sum_univ_one]
  exact funext fun δ => ((hY f hs t).mp ht δ).trans (Y.targetVector_eq t δ).symm

/-- Replace each pair separately, preserving only its regular orbital vector. -/
theorem of_rows (H : Result Y)
    (hp : (D.choice x s).pos.PrincipalRows D Y.groupOrbits.pos)
    (hn : (D.choice x s).neg.PrincipalRows D Y.groupOrbits.neg)
    (hf : B.S.Support (B.P x) s f) : Y.PrincipalSum f := by
  obtain ⟨n,t,_,_,he⟩ := H.transfer f hf
  choose p ep rp using fun j => hp (t j).1
  choose q eq rq using fun j => hn (t j).2
  refine ⟨n,fun j => (p j,q j),?_,fun j => ⟨ep j,eq j⟩⟩
  funext δ
  rw [Finset.sum_apply]
  refine (he δ).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Y.targetVector (t j) δ = Y.targetVector (p j,q j) δ
  rw [Y.targetVector_eq, Y.targetVector_eq]
  unfold LocalGroup.OrderedOrbits.target pair
  rw [Distribution.tensor_apply_tensor, Distribution.tensor_apply_tensor]
  exact congrArg₂ (· * ·) (rp j δ).symm (rq j δ).symm

private theorem sub_support (hf : B.S.Support (B.P x) s f) (hk : B.S.Support (B.P x) s k) :
    B.S.Support (B.P x) s (f - k) := by
  intro e
  constructor
  · intro h z hz
    exact (congrArg₂ (· - ·) ((hf e).1 h z hz) ((hk e).1 h z hz)).trans (sub_self _)
  · intro h z hz
    exact (congrArg₂ (· - ·) ((hf e).2 h z hz) ((hk e).2 h z hz)).trans (sub_self _)

variable (C : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s)

private theorem product_smul {q : C.ambient.stable.Q} (hq : q ∈ C.products) (z : ℂ) :
    z • q ∈ C.products := by
  obtain ⟨p,hp,n,hn,e⟩ := hq
  refine ⟨z • p,C.pos.A.projected.smul_mem z hp,n,hn,fun δ => ?_⟩
  rw [map_smul, Pi.smul_apply, map_smul, e, smul_mul_assoc]

/-- Scalar multiples are taken on the projected transfer image before lifting.
No closure of the abstract principal matching relation is required. -/
theorem of_image (hY : Y.Realizes) (hg : C.Generated) (hf : B.S.Support (B.P x) s f) :
    Y.PrincipalSum f := by
  obtain ⟨q,hq,eq⟩ := C.image hf
  have H : q ∈ C.ambient.projected ∧ ∀ (z : ℂ) (t : SchwartzBruhat (B.group x).X),
      B.S.Support (B.P x) s t → C.rows t = C.values (z • q) → Y.PrincipalSum t := by
    have hspan := hg hq
    clear eq hq
    induction hspan using Submodule.span_induction with
    | mem v hv =>
      exact ⟨hv.2,fun z _ hs he => of_overlap hY (C.common (product_smul C hv.1 z) hs he)⟩
    | zero =>
      refine ⟨C.ambient.projected.zero_mem,fun z t hs he => of_overlap hY ?_⟩
      rw [smul_zero] at he
      exact C.common C.zero_mem_products hs he
    | add v w _ _ hv hw =>
      refine ⟨C.ambient.projected.add_mem hv.1 hw.1,?_⟩
      intro z t hs he
      obtain ⟨a,ha,ea⟩ := C.attain (C.ambient.projected.smul_mem z hv.1)
      have hta := hw.2 z (t-a) (sub_support hs ha) (by
        rw [map_sub, he, ea, smul_add, map_add, add_sub_cancel_left])
      simpa only [sub_add_cancel] using hta.add (hv.2 z a ha ea)
    | smul c v _ hv =>
      refine ⟨C.ambient.projected.smul_mem c hv.1,fun z t hs he => hv.2 (z*c) t hs ?_⟩
      rw [mul_smul, he]
  exact H.2 1 f hf (by rw [one_smul,eq])

end PrincipalSum
end Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts
