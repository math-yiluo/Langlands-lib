import Langlands.Endoscopy.ECR.SelectionExpansion
import Langlands.Endoscopy.ECR.SeriesTrace

/-! # Bounding a twisted distribution by an ordinary class -/

noncomputable section
namespace Langlands.Endoscopy.ECR.TwistedExtension
open OrdinarySelection MeasureTheory BaseChange HarmonicAnalysis
open SmoothRep.IrreducibleGrothendieckProof SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical
universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (θ : MulAut G) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- A sum of ordinary simple classes, each contributing either zero or one twisted trace.
The silent terms allow an exchanged pair to be retained in the ordinary class. -/
inductive TraceBound : SmoothRep.FiniteLengthGrothendieckGroup.{0,u,v} ℂ G → Distribution G → Prop
  | zero : TraceBound 0 0
  | silent (Y : Simple.{u,v} G) : TraceBound (simpleClass Y) 0
  | fixed (Y : Simple.{u,v} G) (T : TwistedExtension θ Y.obj.representation) :
      TraceBound (simpleClass Y) (twistedDistribution μ Y.obj.representation Y.property.2
        T.op.toLinearMap)
  | add {c e f g} : TraceBound c f → TraceBound e g → TraceBound (c+e) (f+g)

namespace TraceBound
variable {θ μ} {c : SmoothRep.FiniteLengthGrothendieckGroup.{0,u,v} ℂ G} {f : Distribution G}

theorem sum {ι : Type*} (s : Finset ι)
    (C : ι → SmoothRep.FiniteLengthGrothendieckGroup.{0,u,v} ℂ G) (F : ι → Distribution G)
    (h : ∀ i ∈ s, TraceBound θ μ (C i) (F i)) : TraceBound θ μ (∑ i ∈ s, C i) (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem silent_class {B : SmoothRep.{0,u,v} ℂ G} (hb : B.IsAdmissible) (hf : B.HasFiniteLength) :
    TraceBound θ μ (ofRepresentation B hf) 0 := by
  obtain ⟨n,X,h⟩ := simpleExpansion (A := B) hb hf
  rw [h,← Finset.sum_const_zero (s := Finset.univ) (M := Distribution G) (ι := Fin n)]
  exact sum _ _ _ (fun i _ => .silent (X i))

private theorem sum_cons {X Y : Type*} [AddCommMonoid Y] (g : X → Y) (x : X) (l : List X) :
    (∑ i : Fin (x :: l).length, g ((x :: l).get i)) =
      g x + ∑ i : Fin l.length, g (l.get i) :=
  Fin.sum_univ_succ (fun i : Fin (l.length + 1) => g ((x :: l).get i))

private theorem series {B : SmoothRep.{0,u,v} ℂ G} {T : TwistedExtension θ B.representation}
    {l b} (s : Series B T l b) (hf : B.HasFiniteLength) :
    TraceBound θ μ (ofRepresentation B hf) (∑ i : Fin l.length, (l.get i).trace μ) := by
  induction s with
  | nil T hz =>
    let : Subsingleton _ := hz
    rw [ofRepresentation_eq_zero_of_subsingleton]
    simp only [List.length_nil,Finset.univ_eq_empty,Finset.sum_empty]
    exact .zero
  | @fixed B T S hs ha hi hc l b tail ih | @paired B T S hs ha hi hc l b tail ih =>
    have hu := subrepresentation_hasFiniteLength hf S
    have hv : (B.quotient S).HasFiniteLength := hf.of_surjective
      (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom (B.mkQ S)))
      (B.mkQ_surjective S)
    have he : SmoothRep.IsShortExact (SmoothRep.hom (B.subtype S)) (SmoothRep.hom (B.mkQ S)) := by
      refine ⟨B.subtype_injective S,B.mkQ_surjective S,?_⟩
      change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
      rw [Submodule.range_subtype,Submodule.ker_mkQ]
    rw [ofRepresentation_shortExact hu hf hv he]
    first
    | rw [sum_cons]
      exact (fixed ⟨B.subrepresentation S,hi,ha⟩ (T.restrict S hs)).add (ih hv)
    | simpa only [zero_add] using (silent_class (θ := θ) (μ := μ) ha hu).add (ih hv)

/-- The ordinary and twisted data of every finite-length admissible extension satisfy the bound. -/
theorem actual {B : SmoothRep.{0,u,v} ℂ G} (T : TwistedExtension θ B.representation)
    (hb : B.IsAdmissible) (hf : B.HasFiniteLength) :
    TraceBound θ μ (ofRepresentation B hf) (twistedDistribution μ B.representation hb T.op.toLinearMap) := by
  obtain ⟨l,b,s⟩ := T.exists_series hb hf
  rw [s.twisted μ hb]
  exact series s hf

theorem length_nonneg (h : TraceBound θ μ c f) : 0 ≤ (total G).onK0 c := by
  induction h with
  | zero => simp
  | silent Y | fixed Y => rw [total_simple]; exact zero_le_one
  | add _ _ i j => rw [map_add]; exact add_nonneg i j

theorem zero_of_length (h : TraceBound θ μ c f) (hz : (total G).onK0 c = 0) : f = 0 := by
  induction h with
  | zero | silent => rfl
  | fixed Y => rw [total_simple] at hz; contradiction
  | add h g i j =>
    rw [map_add] at hz
    have ha := h.length_nonneg
    have hb := g.length_nonneg
    rw [i (by omega), j (by omega),zero_add]

theorem specific_le (h : TraceBound θ μ c f) (Y : Simple.{u,v} G) :
    (specific Y.obj.representation).onK0 c ≤ (total G).onK0 c := by
  induction h with
  | zero => simp
  | silent Z | fixed Z => rw [specific_simple,total_simple]; split <;> simp
  | add _ _ i j => rw [map_add,map_add]; exact add_le_add i j

/-- When the whole ordinary class is supported at `Y`, the twisted distribution is an
integral multiple of a chosen extension, bounded by the ordinary length. -/
theorem scalar (h : TraceBound θ μ c f) (Y : Simple.{u,v} G)
    (T : TwistedExtension θ Y.obj.representation)
    (hy : (specific Y.obj.representation).onK0 c = (total G).onK0 c) :
    ∃ z : ℤ, |z| ≤ (total G).onK0 c ∧ f = (z : ℂ) •
      twistedDistribution μ Y.obj.representation Y.property.2 T.op.toLinearMap := by
  induction h with
  | zero => exact ⟨0,by simp,by simp⟩
  | silent Z => exact ⟨0,by simp [total_simple],by simp⟩
  | fixed Z U =>
    rw [specific_simple,total_simple] at hy
    split at hy
    next e =>
      obtain ⟨ε,hε,h⟩ := T.signed μ U Y.property.2 Y.property.1 Z.property.2 e.some
      rcases hε with rfl | rfl
      · exact ⟨1,by simp [total_simple],by simpa using h⟩
      · exact ⟨-1,by simp [total_simple],by simpa using h⟩
    next => contradiction
  | add h g i j =>
    rw [map_add,map_add] at hy
    have ha := h.specific_le Y
    have hb := g.specific_le Y
    obtain ⟨a,ha',fa⟩ := i (by omega)
    obtain ⟨b,hb',fb⟩ := j (by omega)
    refine ⟨a+b,?_,?_⟩
    · rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add ha' hb')
    · rw [fa,fb,Int.cast_add,add_smul]

end TraceBound
end Langlands.Endoscopy.ECR.TwistedExtension
