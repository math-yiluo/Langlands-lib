import Langlands.Stabilization.Geometric.UnipotentRegularTransfer

/-! # Descent of normalized regular transfer factors -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit.TransferRow

variable {P I : Type} (R : TransferRow P)

theorem mass_unique (π : P → I) (k : P → ℂ) (t : ℂ) (d : I → ℂ)
    (inj : Set.InjOn π R.reps) (cover : ∀ i, d i ≠ 0 → ∃ p ∈ R.reps, π p = i)
    (point : ∀ p ∈ R.reps, t * (R.factor p * k p) = d (π p)) (i : I) :
    t * R.mass π k i = d i := by
  rw [mass,Finset.mul_sum]
  by_cases h : ∃ p ∈ R.reps, π p = i
  · obtain ⟨p,hp,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem (s := R.reps.filter (fun x => π x = π p))
      p (Finset.mem_filter.mpr ⟨hp,rfl⟩)]
    · exact point p hp
    · intro r hr hne
      obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
      exact (hne (inj hr hp he)).elim
  · have hz : d i = 0 := not_ne_iff.mp fun hn => h (cover i hn)
    rw [hz,Finset.sum_eq_zero]
    intro p hp
    exact (h ⟨p,Finset.mem_filter.mp hp⟩).elim

theorem apply_of_mass (π : P → I) (k O : P → ℂ) (U : I → ℂ) (t : ℂ) (d : I → ℂ)
    (h : ∀ p ∈ R.reps, O p = k p * U (π p)) (hm : ∀ i, t * R.mass π k i = d i) :
    t * R.apply O = ∑ᶠ i, d i * U i := by
  have hs : Function.support (fun i => d i * U i) ⊆ ↑(R.reps.image π) := by
    intro i hi
    by_contra hn
    have he : R.mass π k i = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      exact (hn (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mp hp⟩)).elim
    change d i * U i ≠ 0 at hi
    exact hi (by rw [← hm i,he,mul_zero,zero_mul])
  rw [finsum_eq_sum_of_support_subset _ hs,
    R.regroup π k O U h (R.reps.image π) (fun _ hp => Finset.mem_image_of_mem _ hp),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,hm]

variable {F : Type} [Field F] [NumberField F] {A B : PlaceTests F}
    {a : A.Source} {b : B.Target} {M : PlaceMatching a b}
    {v : Place F} {q : (M.locus v).regular} {Δ : I → ℂ} {r : ℂˣ}

/-- Rational orbit descent and pointwise normalized factor compatibility
at one strongly regular point. The map to ambient classes is used only on
matching points. The scalar `r` compares the two transfer normalizations. -/
structure Alignment (M : PlaceMatching a b) (v : Place F) (q : (M.locus v).regular)
    (Δ : I → ℂ) (r : ℂˣ) where
  index : (A v).Index → I
  source : (A v).Index → ℂ
  target : ℂ
  classes : ∀ p, (M.locus v).image q.val p → ∀ s, (M.locus v).image q.val s →
    (index p = index s ↔ LocalTestData.Conjugate p s)
  covers : ∀ i, Δ i ≠ 0 → ∃ p, (M.locus v).image q.val p ∧ index p = i
  factors : ∀ p, (M.locus v).image q.val p →
    target * ((M.factors v).Δ q p * source p) = (r : ℂ) * Δ (index p)

namespace Alignment

variable (D : Alignment M v q Δ r)

def sourceScale (p : (A v).Index) : ℂ := D.source p / ((A v).weight p.1 p.2 : ℂ)

def targetScale : ℂ := D.target * ((B v).weight q.val.1 q.val.2 : ℂ)

theorem mass (i : I) :
    D.targetScale * (localRow M v q).mass D.index D.sourceScale i = (r : ℂ) * Δ i := by
  refine (localRow M v q).mass_unique D.index D.sourceScale D.targetScale
    (fun j => (r : ℂ) * Δ j) ?_ ?_ ?_ i
  · intro p hp s hs he
    exact (M.classes v q).unique p hp s hs
      ((D.classes p ((M.classes v q).in_image _ hp) s ((M.classes v q).in_image _ hs)).mp he)
  · intro j hj
    obtain ⟨p,hp,he⟩ := D.covers j (right_ne_zero_of_mul hj)
    obtain ⟨s,hs,hsp⟩ := (M.classes v q).covers p hp
    exact ⟨s,hs,((D.classes s ((M.classes v q).in_image _ hs) p hp).mpr hsp).trans he⟩
  · intro p hp
    have ha := Complex.ofReal_ne_zero.mpr ((A v).weight_pos p.1 p.2).ne'
    have hb := Complex.ofReal_ne_zero.mpr ((B v).weight_pos q.val.1 q.val.2).ne'
    rw [← D.factors p ((M.classes v q).in_image _ hp)]
    simp only [sourceScale,targetScale,localRow,LocalLocus.Factors.full]
    field_simp

theorem finite {w : FinitePlace F} {q : (M.locus (.inr w)).regular}
    (D : Alignment M (.inr w) q Δ r) (f : (A (.inr w)).Test) (U : I → ℂ)
    (h : ∀ p, (M.locus (.inr w)).image q.val p →
      (a.atPlace (.inr w)).orbital p f = D.source p * U (D.index p)) :
    D.targetScale * (localRow M (.inr w) q).apply
      (fun p => (a.atPlace (.inr w)).classical p f) = (r : ℂ) * ∑ᶠ i, Δ i * U i := by
  rw [mul_finsum]
  refine apply_of_mass _ D.index D.sourceScale _ U D.targetScale
    (fun i => (r : ℂ) * Δ i) ?_ D.mass |>.trans (finsum_congr fun i => mul_assoc _ _ _)
  intro p hp
  have he := h p ((M.classes (.inr w) q).in_image _ hp)
  rw [LocalTestData.OrbitalInputs.orbital,LocalTestData.Measures.normalized_apply] at he
  rw [sourceScale,div_mul_eq_mul_div,← he,mul_div_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr ((A (.inr w)).weight_pos p.1 p.2).ne'

variable {Y : InfinitePlace F → Type}
    {z : InfiniteData.regular (fun w => M.locus (.inl w))}
    {d : ∀ w, Y w → ℂ} {c : InfinitePlace F → ℂˣ}
    (E : ∀ w, Alignment M (.inl w) (InfiniteData.localRow z w) (d w) (c w))

theorem infinite_mass (i : ∀ w, Y w) :
    (∏ w, (E w).targetScale) * (infiniteRow M z).mass
        (fun p w => (E w).index (p w)) (fun p => ∏ w, (E w).sourceScale (p w)) i =
      ((∏ w, c w : ℂˣ) : ℂ) * ∏ w, d w (i w) := by
  rw [infiniteRow,product_mass,Units.coe_prod,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => (E w).mass (i w)

theorem infinite (f : A.infinite.Test) (U : (∀ w, Y w) → ℂ)
    (h : ∀ p : A.infinite.Index, (∀ w, (M.locus (.inl w)).image (z.val w) (p w)) →
      a.joint.orbital p f = (∏ w, (E w).source (p w)) * U (fun w => (E w).index (p w))) :
    (∏ w, (E w).targetScale) * (infiniteRow M z).apply (fun p => a.joint.classical p f) =
      ((∏ w, c w : ℂˣ) : ℂ) * ∑ᶠ i : ∀ w, Y w, (∏ w, d w (i w)) * U i := by
  rw [mul_finsum]
  refine ((infiniteRow M z).apply_of_mass
    (fun p w => (E w).index (p w)) (fun p => ∏ w, (E w).sourceScale (p w))
    (fun p => a.joint.classical p f) U (∏ w, (E w).targetScale)
    (fun i => ((∏ w, c w : ℂˣ) : ℂ) * ∏ w, d w (i w)) ?_
    (infinite_mass (z := z) (d := d) (c := c) E)).trans (finsum_congr fun i => mul_assoc _ _ _)
  intro p hp
  have he := h p (fun w => (M.classes (.inl w) (InfiniteData.localRow z w)).in_image _
    (Fintype.mem_piFinset.mp hp w))
  rw [InfiniteData.Integrals.orbital,LinearMap.smul_apply,smul_eq_mul] at he
  simp only [sourceScale,Finset.prod_div_distrib]
  rw [div_mul_eq_mul_div,← he]
  exact (mul_div_cancel_left₀ _ (InfiniteData.weight_ne_zero p)).symm

end Alignment
end Langlands.Stabilization.Geometric.RegularOrbit.TransferRow
