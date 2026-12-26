import Langlands.Stabilization.Local.InducedSpectrum
import Langlands.Stabilization.Local.EndoscopicPeriodsProof

/-! # Projected fibres and the spectrum of an induced character -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EndoscopicSpectrum.Projection
open Spectral Schwartz Endoscopy.SimultaneousTransfer

universe u v w t s
variable {V W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {Γ : AddSubgroup V} {Λ : AddSubgroup W} (P : Projection Γ Λ)

/-- The point of the torus of `Γ` obtained by composing with the projection:
the point of a parameter `l` goes to the point of `l ∘ p`. -/
def pull (z : Torus Λ) : Torus Γ :=
  ⟨fun x => z.val (P.onHeights x), by
    obtain ⟨_,l,rfl⟩ := z
    exact ⟨l.comp P.p, rfl⟩⟩

theorem pull_contour (μ : W →ₗ[ℝ] ℝ) :
    P.pull (contour 0 (QuotientAddGroup.mk μ)) = contour 0 (QuotientAddGroup.mk (μ.comp P.p)) := by
  rw [contour_zero_mk,contour_zero_mk]
  rfl

theorem pull_regular {g : Torus Γ → ℂ} (hg : g ∈ regular Γ) : g ∘ P.pull ∈ regular Λ := by
  unfold regular at hg
  induction hg using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    exact monomial_regular (P.onHeights x)
  | algebraMap c => exact (regular Λ).algebraMap_mem c
  | add _ _ _ _ ih jh => exact (regular Λ).add_mem ih jh
  | mul _ _ _ _ ih jh => exact (regular Λ).mul_mem ih jh

theorem pull_rational {ι κ : Type v} {r : ι → V} {a : κ → W} (hr : P.Rays r a)
    {F : Torus Γ → ℂ} (hF : IsCorootRational r F) : IsCorootRational a (F ∘ P.pull) := by
  obtain ⟨L,hL,g,hg,he⟩ := hF
  let p : ↥Γ × ℂ → ↥Λ × ℂ := fun x => (P.onHeights x.1, x.2)
  refine ⟨L.map p, ?_, _, P.pull_regular hg, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hne,i,b,hb,hi⟩ := hL x hx
    have hri : r i ≠ 0 := by
      intro h
      rw [h,smul_zero] at hi
      exact hne (Subtype.ext hi)
    obtain ⟨hp,j,c,hc,hj⟩ := hr i hri
    constructor
    · intro h
      have h' : P.p x.1 = 0 := congrArg Subtype.val h
      rw [hi,map_smul] at h'
      exact smul_ne_zero hb.ne' hp h'
    · refine ⟨j,b*c,mul_pos hb hc,?_⟩
      change P.p x.1 = _
      rw [hi,map_smul,hj,mul_smul]
  · intro z hz
    have eq : denominator (L.map p) z = denominator L (P.pull z) := by
      simp only [denominator,List.map_map]
      rfl
    rw [eq] at hz ⊢
    exact he _ hz

theorem series_push (fourier : FourierSeriesStatement.{v}) (full : FullLattice Γ)
    {c : Γ → ℂ} (hc : RapidlyDecreasing c) (μ : W →ₗ[ℝ] ℝ) :
    series (P.push c) (QuotientAddGroup.mk μ) = series c (QuotientAddGroup.mk (μ.comp P.p)) := by
  have hs := rapid_summable fourier full hc (QuotientAddGroup.mk (μ.comp P.p))
  refine Eq.trans ?_ (hs.hasSum.tsum_fiberwise P.onHeights).tsum_eq
  apply tsum_congr
  intro x
  rw [push, ← tsum_mul_left]
  apply tsum_congr
  intro y
  have h : P.onHeights y.val = x := y.property
  rw [phase_mk, phase_mk, ← show P.p y.val = x.val from congrArg Subtype.val h]
  rfl

variable {Z : Type s} {b : Γ → Z} (K : Finset Z)

private theorem bound (hinj : Function.Injective (fun y => (P.onHeights y,b y))) (x : Λ) :
    ∃ S : Finset (P.onHeights ⁻¹' {x}), S.card ≤ K.card ∧ ∀ y, y ∈ S ↔ b y.val ∈ K := by
  let z : (P.onHeights ⁻¹' {x}) → Z := fun y => b y.val
  have hz : Function.Injective z := by
    intro y y' e
    have hy : P.onHeights y.val = x := y.property
    have hy' : P.onHeights y'.val = x := y'.property
    exact Subtype.ext (hinj (Prod.ext (hy.trans hy'.symm) e))
  have hfin : (z ⁻¹' (K : Set Z)).Finite := K.finite_toSet.preimage hz.injOn
  exact ⟨hfin.toFinset, Finset.card_le_card_of_injOn z (fun _ h => hfin.mem_toFinset.mp h)
    hz.injOn, fun _ => hfin.mem_toFinset⟩

theorem push_rapid (hinj : Function.Injective (fun y => (P.onHeights y,b y)))
    {c : Γ → ℂ} (hs : ∀ y, b y ∉ K → c y = 0) (hc : RapidlyDecreasing c) :
    RapidlyDecreasing (P.push c) := by
  intro l N
  obtain ⟨C,hC⟩ := hc (l.comp P.p) N
  refine ⟨K.card * max C 0, fun x => ?_⟩
  obtain ⟨S,hS,he⟩ := P.bound K hinj x
  rw [push, tsum_eq_sum (s := S) (fun y hy => hs _ (mt (he y).mpr hy))]
  calc
    _ ≤ |l x| ^ N * ∑ y ∈ S, ‖c y.val‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ _y ∈ S, max C 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      have hy : P.onHeights y.val = x := y.property
      rw [← show P.p y.val = x.val from congrArg Subtype.val hy]
      exact (hC y.val).trans (le_max_left _ _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (le_max_right _ _)

variable {R : Type u} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
    [LocallyCompactSpace R] [TotallyDisconnectedSpace R] {H : HeightChart R Γ} {j : Type w}
    {O : OrbitalChart H j} {q : O.almost.Q}

omit [Module ℝ V] in
private theorem off_support (hs : ∀ i, b (O.ht i) ∉ K → O.almost.eval i q = 0)
    (y : Γ) (hy : b y ∉ K) : O.component y q = 0 := by
  apply (orbitalQuotient O.compact).2
  intro i
  rw [Geometric.eval_component, map_zero]
  by_cases h : O.ht i = y
  · rw [hs i (by rwa [h]), mul_zero]
  simp [HeightChart.point,h]

theorem slice_push (hinj : Function.Injective (fun y => (P.onHeights y,b y)))
    (hs : ∀ i, b (O.ht i) ∉ K → O.almost.eval i q = 0)
    {x : Λ} {f : O.compact.Q} (hf : P.Slice O q x f) (T : O.compact.Q →ₗ[ℂ] ℂ) :
    T f = P.push (classCoefficient O T q) x := by
  obtain ⟨S,_,he⟩ := P.bound K hinj x
  have eq : f = ∑ y ∈ S, O.component y.val q := by
    apply (orbitalQuotient O.compact).2
    intro i
    rw [hf i, map_sum]
    simp only [Geometric.eval_component, HeightChart.point]
    by_cases h : P.onHeights (O.ht i) = x
    · rw [ite_eq_left h]
      by_cases hb : b (O.ht i) ∈ K
      · let y : ↥(P.onHeights ⁻¹' {x}) := ⟨O.ht i,h⟩
        rw [Finset.sum_eq_single_of_mem y ((he y).mpr hb)]
        · simp [y]
        intro z _ hne
        have h' : O.ht i ≠ z.val := fun e => hne (Subtype.ext e.symm)
        simp [h']
      simp [hs i hb]
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro z _
      have h' : O.ht i ≠ z.val := fun e => h (e.symm ▸ (show P.onHeights z.val = x from z.property))
      simp [h']
  rw [eq, map_sum, push, tsum_eq_sum (s := S)]
  · rfl
  intro y hy
  rw [classCoefficient,off_support K hs _ (mt (he y).mpr hy), map_zero]

theorem projection : ProjectionStatement.{u,v,w,s} := by
  rintro fourier V W _ _ _ _ Γ Λ P full ι κ r a hr R _ _ _ _ _ _ H j O T q f Z b K
    hinj hs hf ⟨hc,F,hF,he⟩
  have eq := fun x => P.slice_push K hinj hs (hf x) T
  refine ⟨eq, ?_⟩
  rw [funext eq]
  refine ⟨⟨P.push_rapid K hinj ?_ hc, _, P.pull_rational hr hF, ?_⟩,
    P.series_push fourier full hc⟩
  · intro y hy
    rw [classCoefficient,off_support K hs y hy,map_zero]
  funext z
  obtain ⟨μ,rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [P.series_push fourier full hc,he]
  exact congrArg F (P.pull_contour μ).symm

theorem inducedSum : InducedSumStatement.{v,t} := by
  intro fourier V W _ _ _ _ Γ Λ P full κ a J _ d c f g h hg
  let U := sequences fourier full a
  let b (L : J) : Λ → ℂ := d L • f L
  have hb : ∀ L, b L ∈ U := by
    intro L
    by_cases hd : d L = 0
    · simp [b,hd]
    exact U.smul_mem _ (hg L hd).1
  have eq : c = ∑ L, b L := by
    funext x
    rw [Finset.sum_apply]
    exact h x
  rw [eq]
  refine ⟨U.sum_mem fun L _ => hb L, ?_⟩
  intro μ
  let z : RealTorus Λ := QuotientAddGroup.mk μ
  calc
    _ = ∑ L, series (b L) z := by
      simp only [series, Finset.sum_apply, Finset.mul_sum]
      refine Summable.tsum_finsetSum (f := fun L y => phase y z * b L y) fun L _ => ?_
      exact rapid_summable fourier full (show Good a (b L) from hb L).1 z
    _ = _ := by
      apply Finset.sum_congr rfl
      intro L _
      by_cases hd : d L = 0
      · simp [b,hd,series]
      rw [← (hg L hd).2 μ]
      simp only [b,series,Pi.smul_apply,smul_eq_mul,mul_left_comm (phase _ z) (d L),tsum_mul_left]
      rfl

theorem inducedSpectrum : InducedSpectrumStatement.{u,v,w,t,s} := ⟨projection, inducedSum⟩

end Langlands.Stabilization.Local.EndoscopicSpectrum.Projection
