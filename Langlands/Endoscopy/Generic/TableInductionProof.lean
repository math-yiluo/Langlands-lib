import Langlands.Endoscopy.Generic.TableInduction
import Langlands.Endoscopy.Generic.TableComparisonProof
import Langlands.Endoscopy.Generic.ClassicalComparisonProof
import Langlands.Endoscopy.Generic.ClassicalInductionProof

/-! # Transfer of a product distribution and induction at table entries -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis Packet ECR ECR.Parabolic
open ClassicalPacket
universe u v w i g r o j b h z e a m p k l n q t y

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
  {M : Set (Key K)}

private theorem tableStable_value (B : PacketTable.{u,v,w,i,g,r,o} K)
    (P : ECR.Parameter.{u,v,w,i} B.C) (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P)
    (f : B.S.ConnectedTest P.group) : tableStable B P L f.val = B.S.connectedValue P L f := by
  simp only [tableStable, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

section
variable {s : A P.I} {L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P}
    {D : Endoscopic.{u,v,w,i,g,max g (r+1),a,o,o} B.S P s}

private theorem productECR_sum (h : ProductECR B L D) (f : B.S.Test P.group)
    (hf : B.S.Support P s f) {m : ℕ} (b : Fin m → D.Tests) (hb : MatchesSum D f b) :
    ∑ j, D.value (b j) = B.S.distribution P L s f := by
  let φ := fun j => SchwartzBruhat.tensor
    (show SchwartzBruhat (B.Y.group D.split.pos.param.group).X from (b j).1.val)
    (show SchwartzBruhat (B.Y.group D.split.neg.param.group).X from (b j).2.val)
  have hs : ∀ x ∈ Function.support (⇑(∑ j, φ j)),
      x.1 ∈ (B.Y.group D.split.pos.param.group).identity ∧
      x.2 ∈ (B.Y.group D.split.neg.param.group).identity := by
    intro x hx
    obtain ⟨j, hj⟩ : ∃ j, φ j x ≠ 0 := by
      by_contra! hn
      apply hx
      simp only [Submodule.coe_sum, Finset.sum_apply, hn, Finset.sum_const_zero]
    change (b j).1.val.val x.1 * (b j).2.val.val x.2 ≠ 0 at hj
    exact ⟨of_not_not (fun hn => hj (by rw [(b j).1.property _ hn, zero_mul])),
      of_not_not (fun hn => hj (by rw [(b j).2.property _ hn, mul_zero]))⟩
  have he : (⇑(∑ j, φ j)) = ∑ j, B.S.tensor (b j).1 (b j).2 := by
    funext x
    simp only [Submodule.coe_sum, Finset.sum_apply]
    rfl
  have hc := h f hf (∑ j, φ j) hs (by rw [he]; exact hb)
  rw [map_sum] at hc
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc
  unfold φ
  rw [Distribution.tensor_apply_tensor, tableStable_value, tableStable_value]
  rfl

/-- Distributional transfer includes the case of a matching sum which does
not come with matching preimages of the separate terms. -/
theorem ProductECR.tensorRelation (h : ProductECR B L D) (m : ℕ) : TensorRelation L D m := by
  unfold TensorRelation
  split
  · intro f hf b hb
    have h' := productECR_sum h f hf (fun _ : Fin 1 => b) (by simpa [MatchesSum, Endoscopic.Matches] using hb)
    simpa using h'
  · exact fun f hf b hb => productECR_sum h f hf b hb
end

namespace TablePackets
variable (X : TablePackets.{u,v,w,i,g,r,o,j,b,h,z,e} F B M)

private theorem transported (x : M) {Q : ECR.Parameter.{u,v,w,i} B.C} (eq : B.P x.val = Q) :
    let Z : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S Q := eq ▸ X.packet x
    Z.full Z.w₀ = (eq ▸ B.packet x.val) := by
  cases eq
  exact X.base x

private theorem factors_datum {x : Key K} {s : A (B.P x).I}
    {T : Transfer.{u,v,w,g,max g (r+1),a} B.S} (D : B.Choice T x s)
    (hp : D.pos.key ∈ M) (hn : D.neg.key ∈ M) (A : ProductData (X.side D.pos hp) (X.side D.neg hn)) :
    (X.factors D hp hn A).datum = B.endoscopic D := by
  have h₁ : (X.side D.pos hp).full (X.side D.pos hp).w₀ = (D.pos.eq ▸ B.packet D.pos.key) :=
    X.transported ⟨_, hp⟩ D.pos.eq
  have h₂ : (X.side D.neg hn).full (X.side D.neg hn).w₀ = (D.neg.eq ▸ B.packet D.neg.key) :=
    X.transported ⟨_, hn⟩ D.neg.eq
  unfold Factors.datum factors
  dsimp only
  rw [h₁, h₂]
  rfl
end TablePackets

/-- Genericity at table keys from the classical comparison, the table
comparison and classical induction. -/
theorem tableInduction_of_inputs
    (cmp : ClassicalComparisonStatement.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,k,l})
    (localTest : TableComparisonStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q})
    (induction : ClassicalInductionStatement.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,k,l,g,t,y}) :
    TableInductionStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q,t,y} := by
  intro F _ _ _ _ _ W _ _ K B M X hs hp
  let family := fun (P : ECR.Parameter.{u,v,w,i} B.C) =>
    {Y : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P |
      ∃ x : M, ∃ e : B.P x.val = P, (e ▸ X.packet x) = Y}
  have htw : TwistDimensions B.C := fun η hη _ d => ⟨B.twist_dim η hη d, B.twist_arthur η hη d⟩
  have applyInd := induction family htw
  have main : ∀ P, TemperedBlocks P → ∀ Y ∈ family P, ∀ w', Y.GenericAt w' := by
    apply applyInd
    · rintro _ ht _ ⟨x, rfl, rfl⟩ hcard w'
      rcases hs x ((X.presents x).2.mpr ht) hcard w' with h | ⟨L, hL, hE⟩
      · exact Or.inl h
      · exact Or.inr ⟨B.principal L, hL, hE⟩
    · rintro _ ht _ ⟨x, rfl, rfl⟩ hcard w' s hsign hne
      obtain ⟨T, D, h₁, h₂, hecr, hg⟩ := hp x ((X.presents x).2.mpr ht) hcard w' s hsign hne
      obtain ⟨A⟩ := (cmp (X.side D.pos h₁)).1 (X.side D.neg h₂)
      refine ⟨X.factors D h₁ h₂ A, localTest B _ _ _ (hg A), ?_,
        ⟨⟨_, h₁⟩, D.pos.eq, rfl⟩, ⟨⟨_, h₂⟩, D.neg.eq, rfl⟩⟩
      rw [X.factors_datum]
      exact hecr.tensorRelation
  exact fun x ht => main _ ((X.presents x).2.mp ht) (X.packet x) ⟨x, rfl, rfl⟩

/-- Genericity of the tempered connected packets over a domain of table keys. -/
theorem tableInduction :
    TableInductionStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,n,q,t,y} :=
  tableInduction_of_inputs classicalComparison tableComparison classicalInduction

end Langlands.Endoscopy.Generic
