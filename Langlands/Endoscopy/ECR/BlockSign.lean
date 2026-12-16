import Langlands.Endoscopy.ECR.CoTempered
import Langlands.Endoscopy.Parameter.TwistPairs

/-! # Pair signs for a representative of an endoscopic splitting -/

noncomputable section
namespace Langlands.Endoscopy.ECR.AubertData
open Packet Langlands.Endoscopy.Parameter.DualPairs
open scoped Classical
universe u v w i g r
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C}
    (B : AubertData S P)

/-- The good infinitesimal constituents indexed by a finite subset of occurrences. -/
def goodClasses (s : Finset P.I) : Multiset B.Class := ∑ j ∈ s, (B.weights j).classes

theorem stable (s : Finset P.I) : (B.goodClasses s).map B.D = B.goodClasses s := by
  change Multiset.mapAddMonoidHom B.D (B.goodClasses s) = _
  simp only [goodClasses, map_sum, Multiset.mapAddMonoidHom_apply, WeightString.classes_stable]

theorem correction_eq (x : A P.I) :
    B.correction x = (-1 : ℂ) ^ (residual B.D (B.goodClasses {j | x j = 0}) ∩
      residual B.D (B.goodClasses {j | x j ≠ 0})).card := by
  let M := B.goodClasses {j | x j = 0}
  let N := B.goodClasses {j | x j ≠ 0}
  have ht : B.goodClasses Finset.univ = M + N :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i = 0)
      (fun i => (B.weights i).classes)).symm
  change parityCharacter (∑ i, x i * overlapWeight B.D (B.goodClasses Finset.univ)
      (B.weights i).classes) = _
  rw [ht, ← parityCharacter_natCast, ← overlapWeight_add B.D M N]
  congr 1
  unfold N goodClasses
  simp only [map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (x i) with hi | hi <;> simp [hi]

variable (W : C.Block → Multiset B.Class)

/-- The sign computed on all constituents of a multiset of blocks. -/
def blockSign (L : Multiset C.Block) : ℂ := (-1 : ℂ) ^ pairCount B.D (L.bind W)

theorem blockSign_factor {L : Multiset C.Block} (F : P.Factor L)
    (e : B.Class ≃ B.Class) (he : ∀ a, B.D (e a) = e (B.D a))
    (ht : ∀ b ∈ L, W (C.twist F.eta b) = (W b).map e) :
    B.blockSign W F.param.blocks = B.blockSign W L := by
  have h : F.param.blocks.bind W = (L.bind W).map e := by
    rw [F.twisted, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr ht
  rw [blockSign, blockSign, h, pairCount_map e he]

variable (hw : ∀ j, W (P.block j) = (B.weights j).classes)
    (hd : ∀ b ∈ P.bad, W (C.dualConj b) = (W b).map B.D)

include hw in
private theorem bind_good (s : Finset P.I) :
    (s.val.map P.block).bind W = B.goodClasses s := by
  rw [Multiset.bind_map]
  simp only [hw]
  rfl

include hw hd in
theorem correction_mul_blockSign (x : A P.I) :
    B.correction x * B.blockSign W P.blocks =
      B.blockSign W (P.plus x) * B.blockSign W (P.minus x) := by
  have hb : (P.bad.map C.dualConj).bind W = (P.bad.bind W).map B.D := by
    rw [Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr hd
  have ht : B.goodClasses Finset.univ = B.goodClasses {j | x j = 0} + B.goodClasses {j | x j ≠ 0} :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i = 0)
      (fun i => (B.weights i).classes)).symm
  rw [B.correction_eq]
  simp only [blockSign, Parameter.blocks, Catalog.expand, Parameter.plus, Parameter.minus,
    Multiset.add_bind, hb, B.bind_good W hw]
  rw [add_right_comm (P.bad.bind W) (B.goodClasses Finset.univ),
    add_right_comm (P.bad.bind W) (B.goodClasses {j | x j = 0}),
    pairCount_add B.invol (B.stable _), pairCount_add B.invol (B.stable _),
    ht, pairCount_union B.D _ _ B.invol (B.stable _) (B.stable _)]
  simp only [pow_add]
  rw [mul_left_comm, mul_left_comm _ (_ * _), ← mul_pow]
  simp [mul_assoc]

include hw hd in
/-- With the pair formula for the three parameter signs and compatible twists,
the two-factor relation reduces to transfer of virtual characters. -/
theorem ecr2_of_blockSign {x : A P.I} (H : Endoscopic S P x)
    (U : AubertData S H.split.pos.param) (V : AubertData S H.split.neg.param)
    (hpos : H.posPacket = U.packet) (hneg : H.negPacket = V.packet)
    (hB : B.beta = B.blockSign W P.blocks)
    (hU : U.beta = B.blockSign W H.split.pos.param.blocks)
    (hV : V.beta = B.blockSign W H.split.neg.param.blocks)
    (twist : ∀ (η : C.U →* ℂˣ), C.character η → (∀ z, η (C.conjugate z) = (η z)⁻¹) →
      ∃ e : B.Class ≃ B.Class, (∀ a, B.D (e a) = e (B.D a)) ∧
        ∀ b, W (C.twist η b) = (W b).map e)
    (transfer : ∀ f, S.Support P x f → ∀ h, H.Matches f h →
      B.aubertSum x f = U.aubertSum 0 h.1.val * V.aubertSum 0 h.2.val) :
    ECR2Statement B.packet H := by
  apply B.ecr2 H U V hpos hneg _ transfer
  obtain ⟨e,he,te⟩ := twist _ H.split.pos.isCharacter H.split.pos.selfDual
  obtain ⟨d,hd',td⟩ := twist _ H.split.neg.isCharacter H.split.neg.selfDual
  rw [hB, hU, hV, B.blockSign_factor W H.split.pos e he (fun b _ => te b),
    B.blockSign_factor W H.split.neg d hd' (fun b _ => td b)]
  exact B.correction_mul_blockSign W hw hd x

end Langlands.Endoscopy.ECR.AubertData
