import Langlands.Endoscopy.CoTempered.InitialFamilyLines
import Langlands.Endoscopy.CoTempered.TableSeparationProof
import Langlands.Endoscopy.CoTempered.InitialPreviousProof
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof

/-! # From family-wise induction to the full Jacquet operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp Multiset
open scoped Classical

universe u g r i o w t v k a

theorem InitialUnitaryStep.line {W : Type w} [DecidableEq W] {X : JacquetSpectrum.{w,v,a} W} {b : W}
    (Z : InitialUnitaryStep X b) (sep : ∀ φ, SeparatesAt X.system φ) :
    UnitaryLine X.system X.code (X.jac b 1) Z.I (replicate 2 (b,1)) 2 :=
  UnitaryLine.of_restriction (S := X.system) (j := X.code) Z.rule (by decide) Z.reduced Z.remove Z.pair.restrict
    (fun _ => sep _) Z.pair.simple

namespace JacquetTable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) (σ : TableOcc B)

private theorem signs (b : W) (d : ℕ) : T.spectrum.gen σ b d ^ 2 = 1 := by
  change TableOcc.gen T.L σ b d ^ 2 = 1
  unfold TableOcc.gen
  split
  · unfold PacketTable.sign
    rcases GoodFamily.addChar_sign ((B.packet σ.key).pairing σ.occ)
      ((B.P σ.key).family.centralRelations.mkQ (e (Classical.choose ‹∃ j, T.L.label σ.key j = (b,d)›)))
      with h | h <;> rw [h] <;> norm_num
  · exact one_pow _

theorem fullCriterion : T.system.Criterion :=
  jacquetCriterion.{w,max t o,max (r+1) g v,i,o,max g (r+1)}
    T.spectrum (fun x b d _ _ => T.signs x b d) T.top

private theorem same {G H J : Index (Quadratic V)} (hg : G.SameFamily H)
    (hj : G.SameFamily J) : H.SameFamily J := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

/-- The starting occurrence as a member of its own restricted spectrum. -/
def selfInFamily : (T.familySpectrum σ).Rep :=
  ⟨σ,by
    have refl (G : Index (Quadratic V)) : G.SameFamily G := by
      cases G <;> simp [Index.SameFamily]
    exact ⟨refl _,rfl⟩⟩

private theorem forget {s : (T.familySpectrum σ).Rep} {A : Module.End ℕ (TableIrr B →₀ ℕ)}
    {φ : Multiset (W × ℕ)}
    (h : PairRestriction (T.familySpectrum σ).system (T.familySpectrum σ).code s A φ) :
    PairRestriction T.system T.spectrum.code s.val A φ := by
  intro u hu
  obtain ⟨z,hz,hp,hg⟩ := h u hu
  exact ⟨z.val,hz,hp,hg⟩

set_option maxHeartbeats 600000 in
private theorem familyOdd (hT : T.system.Criterion) (b : W) (d : ℕ)
    (Y : SegmentPairLine (T.familySpectrum σ) b d)
    (sep : ∀ φ, SeparatesAt (T.familySpectrum σ).system φ)
    (hd : 2 ≤ d) (hk : Odd ((T.spectrum.param σ).count (b,d)))
    (hz : T.spectrum.power b d σ ((T.spectrum.param σ).count (b,d)) = 0) :
    Nonempty (T.spectrum.OddPrevious σ b d) := by
  obtain ⟨l,hl⟩ := hk
  have hc : (T.spectrum.param σ).count (b,d) = 0 + 2*l + 1 := by omega
  obtain ⟨s,_,hi⟩ := Y.peel sep (T.selfInFamily σ) 0 l hc
  let D := Y.previous (σ := T.selfInFamily σ) (s := s) (l := l) (n := 0) hc hi (Or.inl rfl)
  obtain ⟨G,hG⟩ := Y.cuspidal
  have hh : (T.spectrum.param σ).count (b,d) - 1 = 2*l := by omega
  refine T.spectrum.oddPrevious_of_restrict hT (r := s.val) hd ⟨l,hl⟩ hz D hG rfl ?_ ?_
  · rw [hh]
    exact T.forget σ (Y.full sep s l)
  · rw [hh]
    exact T.forget σ (Y.short sep s l).1

theorem reducedInFamily (h : InitialReduced T.system σ) :
    InitialReduced (T.familySpectrum σ).system (T.selfInFamily σ) := by
  intro b d hd hm
  obtain ⟨hc,hz⟩ := h b d hd hm
  refine ⟨hc,?_⟩
  have hv := (T.top σ b d hd hm).some.none_iff.mp hz
  exact (T.familySpectrum σ).single_of_zero b d (T.selfInFamily σ)
    ((T.spectrum.param σ).count (b,d)) hv
end JacquetTable

set_option maxHeartbeats 700000 in
theorem initialFamilyLines : InitialFamilyLinesStatement.{u,g,r,i,o,w,t,v,k} := by
  intro V _ _ K B W _ T F base basis cat hp hi hx
  have sep (σ : TableOcc B) (φ : Multiset (W × ℕ)) :
      SeparatesAt (T.familySpectrum σ).system φ := by
    intro x y hxφ hyφ hg
    obtain ⟨e,⟨X⟩⟩ := hx x.val
    obtain ⟨e',⟨Y⟩⟩ := hx y.val
    have hf := JacquetTable.same x.property.1 y.property.1
    apply Subtype.ext
    exact (tableSeparation T.L x.val y.val cat (hp _) (hp _) X Y hf
      (hxφ.trans hyφ.symm)).2 (hi x.val) (fun b d hb => hg b d (hxφ ▸ hb))
  refine ⟨T.fullCriterion,sep,?_,?_⟩
  · intro H
    constructor
    · intro σ b d hd hk hz
      have hm : (b,d) ∈ T.spectrum.param σ := by
        obtain ⟨l,hl⟩ := hk
        exact count_pos.mp (by omega)
      exact T.familyOdd σ T.fullCriterion b d (H σ b d hd hm).some (sep σ) hd hk hz
    · intro σ b d hd hm hk he _
      obtain ⟨D,_⟩ := (H σ b d hd hm).some.even (sep σ) (T.selfInFamily σ) hk he
      exact ⟨D⟩
  · intro b H σ hr hb ho
    have L := (H σ hb).some.line (sep σ)
    obtain ⟨s,n,hp',hg,hn,hJ,hz⟩ := InitialZero.of_unitaryLine
      (S := (T.familySpectrum σ).system) L (T.selfInFamily σ) (T.reducedInFamily σ hr) hb ho
    exact ⟨s.val,n,hp',hg,hn,hJ,hz⟩

end Langlands.Endoscopy.CoTempered
