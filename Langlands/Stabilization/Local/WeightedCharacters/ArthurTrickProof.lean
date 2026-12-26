import Langlands.Stabilization.Local.WeightedCharacters.ArthurTrick
import Langlands.Stabilization.Local.WeightedCharacters.GeometricStabilizationProof
import Langlands.Stabilization.Local.WeightedCharacters.RelevantDescentProof
import Langlands.Stabilization.Local.WeightedCharacters.NonrelevantDescentProof

/-! # Proof of Arthur's argument for proper Levi stabilization -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter Classical Finset
open scoped _root_.Topology

universe u v w k r i a b c d e y x p q

variable {W : Type k} [Group W] [TopologicalSpace W]

private lemma tempered_stable (H : LocalComparison.{u,v,w,k,r,i} W)
    (τ : (H.R.SB H.base).Q →ₗ[ℂ] ℂ)
    (η : ∀ l, CompactSystem.Row H.R.A (H.R.B l).Q)
    (recη : ∀ l, H.R.maps.compact.Recursion (H.R.maps.phi l) (η l))
    (trace : ∀ g, H.R.J g = (τ.comp (H.R.ordinary.proj H.base)).comp
      (H.R.maps.ordinary.cφ H.base g))
    (above : Set H.Ω) (proper : H.base ∉ above)
    (child : ∀ h ∈ above, ∀ s, H.R.ordinary.child h s ∈ above)
    (h : H.Ω) (hh : h ∈ above) (f : (H.R.B h).Q) : H.R.SI h f = 0 := by
  unfold Spectrum.SI
  induction h using (measure H.R.ordinary.dim).wf.induction with
  | h h ih =>
    have hne : h ≠ H.base := fun he => proper (he ▸ hh)
    have hv : H.R.maps.invariant H.R.J h = 0 := by
      rw [funext trace]
      exact ((compactComparison H.R.maps η recη).2.2.2.2 H.base
        (τ.comp (H.R.ordinary.proj H.base))).2.2.1 h hne
    rw [subtract_step, hv, LinearMap.zero_apply, sum_eq_zero, sub_zero]
    intro s _
    rw [ih _ (H.R.ordinary.smaller h s) (child h hh s), smul_zero]

lemma ArthurTerm.eq (T : ArthurTerm.{u,v,w,k,r,i,a,b,c,d,e,y,x} W) :
    T.endoscopic = T.ordinary := by
  cases T with
  | diagonal H _ τ trace =>
    change H.C.invariantE H.m (H.x H.m) = τ (H.transfer (H.x H.m))
    rw [ComparisonMaps.invariantE, sum_eq_single_of_mem H.t (mem_univ _),
      H.datum, Elliptic.weight_one _ _ rfl, one_mul]
    · exact DFunLike.congr_fun trace _
    · exact fun t _ ht => (ht (H.unique t)).elim
  | tempered H hm τ η recη trace above proper top child =>
    change H.C.invariantE ⊤ (H.x ⊤) = H.D.invariant (fun g => (τ.comp H.transfer).comp
      (H.D.ordinary.cφ H.m g)) ⊤ (H.x ⊤)
    have hv := ((compactComparison H.D H.θ H.recθ).2.2.2.2 H.m
      (τ.comp H.transfer)).2.2.1 ⊤ hm
    rw [hv, LinearMap.zero_apply, ComparisonMaps.invariantE]
    refine sum_eq_zero fun t _ => ?_
    rw [tempered_stable H τ η recη trace above proper child _ (top t), mul_zero]
  | relevant P hc proper C μ J f descent constant integrable F j identify geometry =>
    change C.induced f = ∑ l, (P.d l : ℂ) * ∫ y, ((F l).term (j l y)).ordinary ⊤ ∂μ
    rw [((relevantDescent P hc).2.2 _ C μ J f descent constant integrable).2]
    refine sum_congr rfl fun l _ => congrArg ((P.d l : ℂ) * ·) ?_
    have hl : P.aL l ⊓ P.aGᗮ ≠ ⊥ := by
      intro he
      have h := (P.complementary l).2
      rw [he, sup_bot_eq] at h
      exact proper h
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (identify l y).trans ((geometricStabilization.{u,v,w,k,r,i,a,b,c,d}
      (W := W)).2 (F l) (geometry l hl) (j l y)).1
  | nonrelevant P f s B compat expand =>
    exact ((nonrelevantDescent.{u,v,w,k,r,i,e,y,x}.2 P f).2 s B compat expand)

namespace ArthurFamily

variable (A : ArthurFamily.{u,v,w,k,r,i,a,b,c,d,e,y,x,p,q} W)

lemma span_eq {v : A.V} (hv : v ∈ Submodule.span ℂ A.generators) :
    ∀ᶠ z in 𝓝ˢ (imaginaryAxis A.σ), z ∈ A.regular → A.endoscopic z v = A.ordinary z v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    filter_upwards [A.near v hv] with z hz hr
    have he : z ∈ A.domain v ∩ A.regular := ⟨hz, hr⟩
    rw [A.ordinaryValue v hv z he, A.endoscopicValue v hv z he, ArthurTerm.eq]
  | zero => exact Eventually.of_forall fun z _ => by rw [map_zero, map_zero]
  | add v w _ _ ihv ihw =>
    filter_upwards [ihv, ihw] with z hv hw hr
    rw [map_add, map_add, hv hr, hw hr]
  | smul a v _ ih =>
    filter_upwards [ih] with z hv hr
    rw [map_smul, map_smul, hv hr]

lemma matches_iff (z : A.σ → ℂ) : A.Matches z ↔ A.endoscopic z A.π = A.ordinary z A.π := by
  rw [A.original, A.transferred]
  rfl

end ArthurFamily

theorem arthurTrick : ArthurTrickStatement.{u,v,w,k,r,i,a,b,c,d,e,y,x,p,q} := by
  intro W _ _
  refine ⟨ArthurTerm.eq, ?_⟩
  intro A hχ
  have he := A.span_eq (A.decompose hχ)
  constructor
  · obtain ⟨U, hu, hsub, hU⟩ := mem_nhdsSet_iff_exists.mp he
    exact ⟨U, hu, hsub, fun z hz hr => (A.matches_iff z).2 (hU hz hr)⟩
  · intro hd hc z hz
    have hf := mem_closure_iff_frequently.mp (hd hz)
    obtain ⟨t, ht, heq, ho, hE⟩ := (hf.and_eventually
      ((he.filter_mono (nhds_le_nhdsSet hz)).and (hc z hz))).exists
    exact (A.matches_iff z).2 (hE.symm.trans ((heq ht).trans ho))

end Langlands.Stabilization.Local.WeightedCharacters
