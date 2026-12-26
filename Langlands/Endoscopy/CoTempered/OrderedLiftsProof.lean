import Langlands.Endoscopy.CoTempered.OrderedLifts
import Langlands.Endoscopy.CoTempered.OrderedCyclesProof
import Langlands.Endoscopy.CoTempered.OrderedExtensionProof
import Langlands.Endoscopy.Classification.SignedTensorProof

/-! # The action of Weyl representatives from conjugation on factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketTable.Transfers HarmonicAnalysis
open Langlands.Aubert.Twisted Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart SimultaneousTransfer LocalGroup.OrderedOrbits
open OrderedProduct OrderedResidual OrderedCycles Tempered
open scoped Classical
universe u t v k i g r o a l f b d z

namespace OrderedLifts
variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)
    (θ : ∀ b, MulAut (R.linear.points b))

private theorem embed_injective : Function.Injective (embed R p) := by
  intro m n h
  have e : (R.model p).lift m = (R.model p).lift n := Subtype.ext h
  exact (show Function.LeftInverse (R.model p).project (R.model p).lift from
    (R.model p).section_eq).injective e

private theorem conjugate (w : p.Weyl) (m : R.linear.Levi p) :
    embed R p ((R.lift p w).act m) =
      (R.lift p w).rep * embed R p m * (R.lift p w).rep⁻¹ := (R.lift p w).acts m

private theorem act_iff (w : p.Weyl) (m n : R.linear.Levi p) :
    (R.lift p w).act m = n ↔
      (R.lift p w).rep * embed R p m = embed R p n * (R.lift p w).rep := by
  rw [← (embed_injective R p).eq_iff, conjugate, mul_inv_eq_iff_eq_mul]

private theorem centralizes_iff {H : Type*} [Group H] (u v y : H) :
    Commute (u⁻¹ * v) y ↔ u * y * u⁻¹ = v * y * v⁻¹ := by
  constructor
  · intro h
    calc
      u * y * u⁻¹ = u * (y * (u⁻¹ * v)) * v⁻¹ := by group
      _ = v * y * v⁻¹ := by rw [← h.eq]; group
  · intro h
    show u⁻¹ * v * y = y * (u⁻¹ * v)
    calc
      _ = u⁻¹ * (v * y * v⁻¹) * v := by group
      _ = _ := by rw [← h]; group

private theorem defect_iff (v w : p.Weyl) (m : R.linear.Levi p) :
    Commute ((R.lift p (v * w)).rep⁻¹ * ((R.lift p v).rep * (R.lift p w).rep)) (embed R p m) ↔
      (R.lift p (v * w)).act m = (R.lift p v).act ((R.lift p w).act m) := by
  rw [centralizes_iff, ← (embed_injective R p).eq_iff, conjugate, conjugate, conjugate,
    mul_inv_rev]
  simp only [mul_assoc]

private theorem entry_one {a b : B.C.Block} (h : a = b) (ε : ZMod 2) :
    SignedTensor.entry (fun c => ⇑(θ c)) h ε 1 = 1 := by
  cases h
  by_cases he : ε = 0 <;> simp [SignedTensor.entry, flipBy, he]

private theorem entry_mul {a b : B.C.Block} (h : a = b) (ε : ZMod 2)
    (x y : R.linear.points a) :
    SignedTensor.entry (fun c => ⇑(θ c)) h ε (x * y) =
      SignedTensor.entry (fun c => ⇑(θ c)) h ε x * SignedTensor.entry (fun c => ⇑(θ c)) h ε y := by
  cases h
  by_cases he : ε = 0 <;> simp [SignedTensor.entry, flipBy, he]

private def signedHom (w : p.Weyl) : R.linear.Levi p →* R.linear.Levi p where
  toFun := signed R p θ w
  map_one' := Prod.ext (funext fun j => entry_one R θ (SignedTensor.source w.preserves j) _) rfl
  map_mul' _ _ := Prod.ext
    (funext fun j => entry_mul R θ (SignedTensor.source w.preserves j) _ _ _) rfl

private theorem signed_residual (w : p.Weyl) (h : (B.group p.residual).X) :
    signed R p θ w (1,h) = (1,h) :=
  Prod.ext (funext fun j => entry_one R θ (SignedTensor.source w.preserves j) _) rfl

private theorem signed_one (m : R.linear.Levi p) : signed R p θ 1 m = m := by
  refine Prod.ext (funext fun j => ?_) rfl
  change flipBy (θ (p.gl j)) 0 (m.1 j) = m.1 j
  simp [flipBy]

private theorem signed_mul (hi : ∀ j, Function.Involutive (θ (p.gl j)))
    (v w : p.Weyl) (m : R.linear.Levi p) :
    signed R p θ (v * w) m = signed R p θ v (signed R p θ w m) := by
  refine Prod.ext (funext fun j => ?_) rfl
  exact SignedTensor.entry_add (fun c => ⇑(θ c))
    (SignedTensor.source w.preserves (v.perm.symm j)) (SignedTensor.source v.preserves j)
    (hi j) (v.flip j) (w.flip (v.perm.symm j)) _

private theorem component_ext {ι : Type*} [Finite ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, Group (M i)] {N H : Type*} [Group N] [Group H]
    (f g : ((∀ i, M i) × N) →* H)
    (h : ∀ i y, f (Pi.mulSingle i y, 1) = g (Pi.mulSingle i y, 1))
    (k : ∀ z, f (1,z) = g (1,z)) : ∀ m, f m = g m := by
  have e : f.comp (MonoidHom.inl _ _) = g.comp (MonoidHom.inl _ _) :=
    MonoidHom.pi_ext h
  rintro ⟨y,z⟩
  have he : f (y,1) = g (y,1) := DFunLike.congr_fun e y
  rw [show (y,z) = (y,1) * (1,z) by simp, map_mul, map_mul, he, k]

private theorem agrees (H : Generators R p θ) (w : p.Weyl)
    (hw : (∃ σ, w = (p.permGen σ).2) ∨ (∃ j, w = (p.reflGen j).2)) :
    ∀ m, (R.lift p w).act m = signed R p θ w m := by
  obtain ⟨h,k⟩ := H.factors w hw
  refine component_ext (R.lift p w).act.toMulEquiv.toMonoidHom (signedHom R p θ w)
    (fun j y => (act_iff R p w _ _).mpr (h j y)) ?_
  intro z
  change (R.lift p w).act (1,z) = signed R p θ w (1,z)
  rw [signed_residual, act_iff]
  exact k z

private theorem reflection_square (j : Fin p.t) :
    (p.reflGen j).2 * (p.reflGen j).2 = 1 := by
  refine PacketTable.Presentation.Weyl.ext (funext fun i => ?_) rfl
  change (Pi.single (M := fun _ => ZMod 2) j 1) i + (Pi.single (M := fun _ => ZMod 2) j 1) i = 0
  by_cases e : i = j
  · subst i
    rw [Pi.single_eq_same]
    decide
  · simp [e]

private theorem reflection_entry (j : Fin p.t) (m : R.linear.Levi p) :
    (signed R p θ (p.reflGen j).2 m).1 j = θ (p.gl j) (m.1 j) := by
  change flipBy (θ (p.gl j)) ((Pi.single (M := fun _ => ZMod 2) j 1) j) (m.1 j) = _
  simp [flipBy]

private theorem criterion : Generators R p θ ↔ (∀ j, Function.Involutive (θ (p.gl j))) ∧
    ∀ w m, (R.lift p w).act m = signed R p θ w m := by
  constructor
  · intro H
    have mul (v w : p.Weyl) (m : R.linear.Levi p) :=
      (defect_iff R p v w m).mp (H.defect v w m)
    have unit (m : R.linear.Levi p) : (R.lift p 1).act m = m := by
      apply (R.lift p 1).act.injective
      rw [← mul, one_mul]
    have hi (j) : Function.Involutive (θ (p.gl j)) := by
      intro y
      have h := agrees R p θ H (p.reflGen j).2 (Or.inr ⟨j,rfl⟩)
      let m : R.linear.Levi p := (Pi.mulSingle j y, 1)
      have hh := mul (p.reflGen j).2 (p.reflGen j).2 m
      rw [reflection_square, unit, h, h] at hh
      have eq := congrArg (fun z : R.linear.Levi p => z.1 j) hh.symm
      rw [reflection_entry, reflection_entry] at eq
      simpa only [m, Pi.mulSingle_eq_same] using eq
    refine ⟨hi, ?_⟩
    have all (z : p.Normalizer) : ∀ m, (R.lift p z.2).act m = signed R p θ z.2 m := by
      have hz : z ∈ Subgroup.closure
          (Set.range p.residualGen ∪ Set.range p.permGen ∪ Set.range p.reflGen) := by
        rw [p.closure_generators]
        exact Subgroup.mem_top _
      induction hz using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with ((⟨a,rfl⟩ | ⟨σ,rfl⟩) | ⟨j,rfl⟩)
        · exact fun m => (unit m).trans (signed_one R p θ m).symm
        · exact agrees R p θ H _ (Or.inl ⟨σ,rfl⟩)
        · exact agrees R p θ H _ (Or.inr ⟨j,rfl⟩)
      | one => exact fun m => (unit m).trans (signed_one R p θ m).symm
      | mul a b _ _ ha hb =>
        intro m
        rw [Prod.snd_mul, mul, ha, hb, signed_mul R p θ hi]
      | inv a _ ha =>
        intro m
        apply (R.lift p a.2).act.injective
        rw [Prod.snd_inv, ← mul, mul_inv_cancel, unit, ha, ← signed_mul R p θ hi,
          mul_inv_cancel, signed_one]
    exact fun w => all (1,w)
  · rintro ⟨hi, act⟩
    constructor
    · intro v w m
      rw [defect_iff, act, act, act, signed_mul R p θ hi]
    · intro w _
      refine ⟨fun j y => (act_iff R p w _ _).mp (act w _), ?_⟩
      intro h
      exact (act_iff R p w _ _).mp ((act w (1,h)).trans (signed_residual R p θ w h))

end OrderedLifts
open OrderedLifts

set_option maxHeartbeats 3000000 in
/-- Recover the signed Levi action and apply the cycle comparison with the same cuts. -/
theorem orderedLifts : OrderedLiftsStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,z} := by
  refine ⟨fun R _ p θ => criterion R p θ, ?_⟩
  intro horb ho hm W _ _ L G hp K x hx Λ S A R p J
  obtain ⟨hi,hl⟩ := (criterion R p J.θ).mp J.generators
  refine orderedCycles.{u,t,v,k,i,g,r,o,a,l,f,b,d,z}.2 L G hp hx A R p
    ⟨J.unpaired, J.θ, J.T, J.Q, hi, hl, J.Y, ?_⟩
  intro H s
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let : CharZero A.P.F.Carrier := Algebra.charZero_of_charZero (Padic A.P.p) A.P.F.Carrier
  obtain ⟨grid,X,V,m,C,sol,norm⟩ := J.chart s
  refine ⟨grid,X,V,m,C,sol,?_⟩
  intro w c hc
  obtain ⟨T, hn⟩ := norm w c hc
  exact ⟨T, orderedExtension.2 horb ho hm J.Q C hc T hn⟩

end Langlands.Endoscopy.CoTempered
