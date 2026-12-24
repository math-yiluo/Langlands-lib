import Langlands.Covering.KazhdanPatterson.KPCellWeylBalanceStatement
import Langlands.Covering.KazhdanPatterson.KPSignedPacketMomentProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteSquareSeparation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Filter Topology
open scoped Real
namespace Langlands.KazhdanPatterson
open RankTwoMoments

variable {W I : Type}
local notation "Words" => List (W × ℕ × ℤ)

/-- For a discrete expansion, being represented by line densities is equivalent
to zero total mass on every joint system of traces and determinants. -/
theorem KPDiscreteWordSum.lineTrace_iff {z : I → W → Pair} {e : I → ℂ} {t : Words → ℂ}
    (h : KPDiscreteWordSum z e t) (w₀ : W) :
    let σ := fun k w => (RankTwoMoments.trace (z k w), det (z k w))
    LineTrace t ↔ ∀ y : W → ℂ × ℂ, HasSum (fun k : {k // σ k = y} => e k.val) 0 := by
  classical
  intro σ
  constructor
  · intro ht y
    by_cases he : ∃ k, σ k = y ∧ e k ≠ 0
    · obtain ⟨k,rfl,hk⟩ := he
      have hy : ∀ w, Hermitian (z k w) := fun w => (h.1.choose_spec k hk w).1
      have hf : KPDiscreteWordFibre z e (z k) (fun i : {i // σ i = σ k} => i.val) := by
        refine ⟨Subtype.val_injective,fun j _ => ?_⟩
        constructor
        · rintro ⟨i,rfl⟩ w
          exact Prod.mk.inj (congrFun i.property w)
        · exact fun hj => ⟨⟨j,funext fun w => Prod.ext (hj w).1 (hj w).2⟩,rfl⟩
      exact (h.moment w₀ hy ht hf).hasSum
    · have hz : (fun k : {k // σ k = y} => e k.val) = 0 := by
        funext k
        exact by_contra fun hne => he ⟨k.val,k.property,hne⟩
      rw [hz]
      exact hasSum_zero
  · intro he
    have ht : t = 0 := by
      funext l
      have hs := (h.2 l).tsum_fiberwise σ
      let f := fun y : W → ℂ × ℂ => (l.map fun a => (y a.1).1 ^ a.2.1 * (y a.1).2 ^ a.2.2).prod
      have hz (y : W → ℂ × ℂ) : (∑' i : σ ⁻¹' {y}, word l (z i.val) * e i.val) = 0 := by
        calc
          _ = ∑' i : {k // σ k = y}, f y * e i.val := by
            apply tsum_congr
            intro i
            exact congrArg (fun r => f r * e i.val) i.property
          _ = _ := by rw [tsum_mul_left, (he y).tsum_eq, mul_zero]
      simp only [hz] at hs
      exact hs.unique hasSum_zero
    rw [ht]
    exact LineTrace.zero

variable {v : I → ℝ → W → Pair} {c : I → ℝ → ℂ} {F : ℝ → List (W × ℕ × ℤ) → ℂ}

private theorem row_limit {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {D : ℝ → Set X} {p q : X × I × ℝ → ℂ} {a b d : I → ℝ → ℂ}
    (hv : ∀ i w, UnitaryLine fun t => v i t w)
    (ho : Tendsto (fun R => μ (D R)ᶜ) atTop (𝓝 0))
    (hp : ∀ R, Integrable p ((μ.restrict (D R)).prod (Measure.count.prod volume)))
    (hq : Integrable q (μ.prod (Measure.count.prod volume)))
    (hc : IsPoleNumerator c) (hd : IsPoleNumerator d) (he : ∀ i, c i 0 = d i 0)
    (hm : ∀ᶠ R : ℝ in atTop, ∀ᵐ t ∂volume, ∀ i,
      lineRowTruncation μ (D R) p q i t = 2 * R * a i t + b i t + π * pairedPole (c i) (d i) (R / π) t) :
    LineAsymptotic atTop id (fun R l =>
      lineSum (fun i t => word l (v i t) * ∫ x in D R, p (x,i,t) ∂μ) - weylAtom v c 1 l) := by
  let Q := fun (R : ℝ) i t => 2 * R * a i t + b i t + π * pairedPole (c i) (d i) (R / π) t
  have hQ : DiagonalExpansion Q a b c d := by
    refine ⟨he,?_⟩
    filter_upwards [hm] with R hR
    exact ⟨(lineRowTruncation_integrable (hp R) hq).congr hR, fun _ _ _ => rfl⟩
  let H := fun R (l : Words) => lineSum (fun i t => word l (v i t) * ∫ x in D R, p (x,i,t) ∂μ)
  exact hQ.lineAsymptotic (F := H) (m := 1) hc hd hv (fun l => by
    refine (lineRowTruncation_tendsto hv ho hp hq l).congr' ?_
    filter_upwards [hm] with R hR
    rw [div_one]
    exact congrArg (· - H R l) (lineSum_congr (hR.mono fun t ht i =>
      congrArg (word l (v i t) * ·) (ht i))))

/-- Keep the point mass at zero explicit when passing from the unweighted
truncation formula to all mixed words. -/
theorem KPCellLineRows.lineAsymptotic (h : KPCellLineRows v c F) :
    LineAsymptotic atTop id (fun R l => F R l - weylAtom v c 1 l) := by
  obtain ⟨X,_,_,_,_,μ,_,P,_,_,_,hv,s,T,D,p,q,a,b,d,hs,hL,⟨rows⟩,ho,hq,hc,hd,he,hm⟩ := h
  have hF : F = fun R l => lineSum (fun i t => word l (v i t) * ∫ x in D R, p (x,i,t) ∂μ) :=
    funext fun R => funext fun l => (hL R l).trans (rows.integral P R l (hs l))
  rw [hF]
  exact row_limit hv ho rows.integrable hq hc hd he hm

/-- The crossed coefficient at zero gives a bounded discrete expansion. -/
theorem KPCellLineRows.atom (h : KPCellLineRows v c F) (n : ℂ) :
    KPDiscreteWordSum (fun i => v i 0) (fun i => n * ((π : ℂ) * c i 0))
      (fun l => n * weylAtom v c 1 l) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hv,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := h
  refine ⟨⟨fun _ => 2, fun i _ w => (hv i w).bounds 0⟩, fun l => ?_⟩
  obtain ⟨B,_,hB⟩ := unitaryLine_word_bound hv l
  have hs : Summable fun i => word l (v i 0) * c i 0 := by
    refine Summable.of_norm_bounded (hc.2.2.1.norm.mul_left B) fun i => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB i 0) (norm_nonneg _)
  simp only [weylAtom,div_one]
  exact ((hs.hasSum.mul_left (π : ℂ)).mul_left n).congr_fun fun i => by ring

private theorem line_iff_of_difference {t u : Words → ℂ}
    (h : LineTrace (fun l => t l - u l)) : LineTrace t ↔ LineTrace u := by
  constructor
  · intro ht
    simpa only [sub_sub_cancel] using ht.sub h
  · intro hu
    simpa only [neg_one_mul,sub_neg_eq_add,sub_add_cancel] using h.sub (hu.scale (-1))

private theorem cells_constant {G : ℝ → Words → ℂ} {P Q B T : Words → ℂ} {n : ℂ}
    (hf : LineAsymptotic atTop id (fun R l => F R l - P l))
    (hg : LineAsymptotic atTop id (fun R l => G R l - Q l))
    (hc : ∀ l, ∃ a : ℂ, Tendsto (fun R : ℝ => F R l - n * G R l - (R : ℂ) * a)
      atTop (𝓝 (B l - T l))) : LineTrace (fun l => T l - (B l - (P l - n * Q l))) := by
  let L := fun l => T l - (B l - (P l - n * Q l))
  have hn : LineAsymptotic atTop id (fun R l => n * (G R l - Q l)) := by
    obtain ⟨t,ht,h⟩ := hg
    refine ⟨_,ht.scale n,fun l => ?_⟩
    obtain ⟨b,hb⟩ := h l
    exact ⟨n*b,(hb.const_mul n).congr' (Eventually.of_forall fun R => by ring)⟩
  have hz (_l : Words) : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 (0 : ℂ)) := tendsto_const_nhds
  have hL (l : Words) : Tendsto (fun _ : ℝ => L l) atTop (𝓝 (L l)) := tendsto_const_nhds
  have hbal (l : Words) : ∃ a : ℂ, Tendsto (fun R : ℝ =>
      (L l + (F R l - P l)) - (0 + n * (G R l - Q l)) - (R : ℂ) * a) atTop (𝓝 0) := by
    obtain ⟨a,ha⟩ := hc l
    refine ⟨a,?_⟩
    have h := ha.sub_const (B l - T l)
    simp only [sub_self] at h
    refine h.congr' (Eventually.of_forall fun R => ?_)
    unfold L
    ring
  obtain ⟨t,u,ht,hu,h⟩ := compare_of_cutoff (r := id) (l := (atTop : Filter ℝ)) (W := W) tendsto_id (T := L) (G := fun _ => L)
    (O := fun _ _ => 0) (U := fun _ => 0) hL hz hf hn hbal
  have he : L = fun l => u l - t l := by
    funext l
    exact eq_sub_of_add_eq (by simpa using h l)
  change LineTrace L
  rw [he]
  exact hu.sub ht

/-- The continuous line criterion for an affine comparison of complementary
cell integrals, including the signed fixed terms of both Weyl expansions. -/
theorem kpCellWeylBalance : KPCellWeylBalanceStatement := by
  intro W I J w₀ n v u c d L F G B T hf hg hlim pole
  have h := cells_constant hf.lineAsymptotic hg.lineAsymptotic hlim
  refine ⟨h,?_⟩
  intro A z e t hz hb Z a σ
  have hp : KPDiscreteWordSum (fun i => v i 0) (fun i => (π : ℂ) * c i 0) (weylAtom v c 1) := by
    simpa only [one_mul] using hf.atom 1
  have hs : KPDiscreteWordSum Z a (fun l => t l - pole l) := by
    have he : a = Sum.elim e (fun k => -(Sum.elim (fun i => (π : ℂ) * c i 0)
        (fun j => -(n * ((π : ℂ) * d j 0))) k)) := by
      funext k
      rcases k with k | k | k <;> simp [a]
    rw [he]
    exact hz.sub (hp.sub (hg.atom n))
  have hh : LineTrace (fun l => T l - (t l - pole l)) := by
    convert h.sub (hb.scale (-1)) using 1
    funext l
    unfold pole
    ring
  exact (line_iff_of_difference hh).trans (hs.lineTrace_iff w₀)

end Langlands.KazhdanPatterson
