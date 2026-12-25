import Langlands.Endoscopy.Cover.RootParameter

/-! # Restricting orbit choices and factoring the Weil cochain -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover
open _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open scoped Classical

universe u v w

namespace CoverDatum.RootInclusion

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {R J S : Type v} [Finite R] [Finite J] [Finite S]
    {D : CoverDatum F K T R} {H : CoverDatum F K T J} {Q : CoverDatum F K T S}
    (i : H.RootInclusion D) (j : Q.RootInclusion D)
    {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}

theorem weilFix_eq (q : W →ₜ* (K ≃ₐ[F] K)) (a : J) : H.weilFix q a = D.weilFix q (i.index a) := by
  ext w
  change H.act (q w) a = a ↔ D.act (q w) (i.index a) = i.index a
  rw [← i.act, i.index.injective.eq_iff]

theorem weilPairFix_eq (q : W →ₜ* (K ≃ₐ[F] K)) (a : J) :
    H.weilPairFix q a = D.weilPairFix q (i.index a) := by
  ext w
  change (H.act (q w) a = a ∨ H.act (q w) a = H.neg a) ↔
    D.act (q w) (i.index a) = i.index a ∨ D.act (q w) (i.index a) = D.neg (i.index a)
  rw [← i.act, ← i.neg, i.index.injective.eq_iff, i.index.injective.eq_iff]

private theorem preimage_act {s : K ≃ₐ[F] K} {a : J} {b : R}
    (h : i.index a = D.act s b) : ∃ c, i.index c = b := by
  refine ⟨H.act s⁻¹ a, ?_⟩
  rw [i.act, h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

private theorem preimage_orbit {a : J} {b : R}
    (h : ∃ w, i.index a = D.act (q w) b ∨ i.index a = D.neg (D.act (q w) b)) :
    ∃ c, i.index c = b := by
  obtain ⟨w, hw | hw⟩ := h
  · exact i.preimage_act hw
  · exact i.preimage_act (a := H.neg a) (s := q w) (by rw [i.neg, hw, D.invol])

private theorem orbit_iff (q : W →ₜ* (K ≃ₐ[F] K)) (a b : J) :
    (∃ w, a = H.act (q w) b ∨ a = H.neg (H.act (q w) b)) ↔
    (∃ w, i.index a = D.act (q w) (i.index b) ∨ i.index a = D.neg (D.act (q w) (i.index b))) := by
  simp only [← i.act, ← i.neg, i.index.injective.eq_iff]

/-- A Weil choice restricts because both stabilizers are unchanged and the
subset is a union of signed orbits. -/
theorem restrict (A : D.WeilChoice q) : ∃ B, i.Restricts A B := by
  let r := ((Set.finite_univ : (Set.univ : Set J).Finite).toFinset).filter
    (fun a => i.index a ∈ A.reps)
  have hr (a : J) : a ∈ r ↔ i.index a ∈ A.reps := by simp [r]
  refine ⟨{ reps := r
            trans := fun a => A.trans (i.index a)
            v₀ := fun a => A.v₀ (i.index a)
            v₁ := fun a => A.v₁ (i.index a)
            gauge := i.gauge A.gauge
            orbit := ?_
            transversal := ?_
            v₀_mem := ?_
            pair_transversal := ?_
            positive := ?_ }, ⟨hr, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩⟩
  · intro b
    obtain ⟨d, ⟨hd, he⟩, hu⟩ := A.orbit (i.index b)
    obtain ⟨a, rfl⟩ := i.preimage_orbit he
    refine ⟨a, ⟨(hr _).mpr hd, (i.orbit_iff q _ _).mpr he⟩, ?_⟩
    rintro c ⟨hc, h⟩
    exact i.index.injective (hu _ ⟨(hr _).mp hc, (i.orbit_iff q _ _).mp h⟩)
  · intro a ha
    rw [i.weilPairFix_eq]
    exact A.transversal _ ((hr _).mp ha)
  · intro a ha
    rw [i.weilFix_eq]
    exact A.v₀_mem _ ((hr _).mp ha)
  · intro a ha
    rw [i.weilFix_eq, i.weilPairFix_eq]
    exact A.pair_transversal _ ((hr _).mp ha)
  · intro b
    change i.index b ∈ A.gauge.pos ↔ _
    rw [A.positive]
    constructor
    · rintro ⟨d, hd, t, ht, he⟩
      obtain ⟨a, rfl⟩ := i.preimage_act he
      exact ⟨a, (hr _).mpr hd, t, ht, i.index.injective (he.trans (i.act _ _).symm)⟩
    · rintro ⟨a, ha, t, ht, rfl⟩
      exact ⟨i.index a, (hr _).mp ha, t, ht, i.act _ _⟩

variable (hc : ∀ a, a ∈ Set.range j.index ↔ a ∉ Set.range i.index)

private theorem filter_prod {M : Type*} [CommMonoid M] (s : Finset R) (t : Finset J)
    (P : R → Prop) [DecidablePred P] (hP : ∀ b, P b ↔ b ∈ Set.range i.index)
    (h : ∀ a, a ∈ t ↔ i.index a ∈ s) (f : R → M) (g : J → M)
    (he : ∀ a, g a = f (i.index a)) : ∏ a ∈ t, g a = ∏ a ∈ s with P a, f a := by
  refine Finset.prod_bij (fun a _ => i.index a) ?_ (fun _ _ _ _ heq => i.index.injective heq)
    ?_ (fun a _ => he a)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨(h _).mp ha, (hP _).mpr ⟨a, rfl⟩⟩
  · intro b hb
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    obtain ⟨a, rfl⟩ := (hP _).mp hp
    exact ⟨a, (h _).mpr hs, rfl⟩

section
include hc

private theorem partition {M : Type*} [CommGroup M] {s : Finset R} {t : Finset J} {u : Finset S}
    {f : R → M} {g : J → M} {k : S → M}
    (ht : ∀ a, a ∈ t ↔ i.index a ∈ s) (hu : ∀ a, a ∈ u ↔ j.index a ∈ s)
    (hg : ∀ a, g a = f (i.index a)) (hk : ∀ a, k a = f (j.index a)) :
    ∏ a ∈ u, k a = (∏ a ∈ s, f a) / ∏ a ∈ t, g a := by
  rw [eq_div_iff_mul_eq'', i.filter_prod s t (fun b => b ∈ Set.range i.index)
    (fun _ => Iff.rfl) ht f g hg, j.filter_prod s u (fun b => b ∉ Set.range i.index)
    (fun b => (hc b).symm) hu f k hk, Finset.prod_filter_mul_prod_filter_not]

theorem tits (p : D.Gauge) sr :
    Q.titsValue (j.gauge p) sr = D.titsValue p sr / H.titsValue (i.gauge p) sr := by
  unfold titsValue
  refine i.partition j hc (f := D.labelSign) (g := H.labelSign) (k := Q.labelSign) ?_ ?_ ?_ ?_
  · intro a
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
      gauge, Set.mem_preimage, i.act]
  · intro a
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
      gauge, Set.mem_preimage, j.act]
  · intro a; rw [labelSign, labelSign, i.label]
  · intro a; rw [labelSign, labelSign, j.label]

theorem change (p r : D.Gauge) s : Q.gaugeChange (j.gauge p) (j.gauge r) s =
    D.gaugeChange p r s / H.gaugeChange (i.gauge p) (i.gauge r) s := by
  unfold gaugeChange
  rw [← map_div]
  apply congrArg
  refine i.partition j hc (f := D.labelSign) (g := H.labelSign) (k := Q.labelSign) ?_ ?_ ?_ ?_
  · intro a
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
      gauge, Set.mem_preimage, i.act]
  · intro a
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
      gauge, Set.mem_preimage, j.act]
  · intro a; rw [labelSign, labelSign, i.label]
  · intro a; rw [labelSign, labelSign, j.label]

end

private theorem change_self (p : D.Gauge) s : D.gaugeChange p p s = 1 := by
  unfold gaugeChange
  suffices h : (∏ a ∈ (Set.finite_univ : (Set.univ : Set R).Finite).toFinset with
      (a ∈ p.pos ∧ D.act s⁻¹ a ∉ p.pos ∧ a ∈ p.pos ∧ D.act s⁻¹ a ∈ p.pos) ∨
      (a ∈ p.pos ∧ D.act s⁻¹ a ∈ p.pos ∧ a ∉ p.pos ∧ D.act s⁻¹ a ∈ p.pos), D.labelSign a) = 1 by
    rw [h, map_one]
  refine Finset.prod_eq_one ?_
  intro a ha
  rcases (Finset.mem_filter.mp ha).2 with ⟨_, hn, _, h⟩ | ⟨h, _, hn, _⟩ <;> exact (hn h).elim

section
include hc

theorem product (art : Subgroup W → W → Kˣ) (χ : R → Kˣ → ℂˣ)
    {A : D.WeilChoice q} {B : H.WeilChoice q} {C : Q.WeilChoice q}
    (hB : i.Restricts A B) (hC : j.Restricts A C) (w : W) :
    C.product art (χ ∘ j.index) w = A.product art χ w / B.product art (χ ∘ i.index) w := by
  unfold WeilChoice.product
  rw [← map_div]
  apply congrArg
  refine i.partition j hc (M := DualPoints (cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))) hB.reps hC.reps ?_ ?_
  · intro a
    simp only [Function.comp_apply, hB.trans, hB.zero, hB.one, i.weilFix_eq, i.weilPairFix_eq,
      ← i.act, i.label]
  · intro a
    simp only [Function.comp_apply, hC.trans, hC.zero, hC.one, j.weilFix_eq, j.weilPairFix_eq,
      ← j.act, j.label]

theorem parameter (art : Subgroup W → W → Kˣ) (χ : R → Kˣ → ℂˣ) (p : D.Gauge)
    {A : D.WeilChoice q} {B : H.WeilChoice q} {C : Q.WeilChoice q}
    (hB : i.Restricts A B) (hC : j.Restricts A C) (w : W) :
    C.chiParameter art (j.gauge p) (χ ∘ j.index) w =
      A.chiParameter art p χ w / B.chiParameter art (i.gauge p) (χ ∘ i.index) w := by
  unfold WeilChoice.chiParameter
  rw [hB.positive, hC.positive, i.change j hc, i.product j hc art χ hB hC, mul_div_mul_comm]

end

private theorem conjugate [TopologicalSpace K] {art : Subgroup W → W → Kˣ}
    (hf : D.ParameterFormulas q art) {χ : R → Kˣ → ℂˣ}
    (hχ : D.IsChi χ) (ht : D.IsContinuous χ) (p : D.Gauge) (A B : D.WeilChoice q) :
    ∃ a : AnalyticDual (torusAction F K T), ∀ w,
      B.chiParameter art p χ w = a * A.chiParameter art p χ w * (q w • a⁻¹) := by
  obtain ⟨a, ha⟩ := (hf.2.2 χ hχ ht).2.1 p p A B
  exact ⟨a, fun w => by simpa only [change_self, mul_one] using ha w⟩

end CoverDatum.RootInclusion

open CoverDatum.RootInclusion in
theorem rootParameter : RootParameterStatement := by
  intro F K _ _ _ _ T R J S _ _ _ D H Q i j hc
  refine ⟨i.tits j hc, i.change j hc, ?_⟩
  intro W _ _ q A
  obtain ⟨B₀, hB₀⟩ := i.restrict A
  obtain ⟨C₀, hC₀⟩ := j.restrict A
  refine ⟨⟨_, hB₀⟩, ⟨_, hC₀⟩, ?_⟩
  intro art χ p χH χQ rG rH rQ
  refine ⟨fun B C hB hC => i.parameter j hc art χ p hB hC, ?_⟩
  intro hfH hfQ hH htH hQ htQ B C
  obtain ⟨a, ha⟩ := conjugate hfH hH htH (i.gauge p) B B₀
  obtain ⟨b, hb⟩ := conjugate hfQ hQ htQ (j.gauge p) C C₀
  refine ⟨a * b, ?_⟩
  intro w
  have h : rQ C₀ w = rG w / rH B₀ w := i.parameter j hc art χ p hB₀ hC₀ w
  have ha' : rH B₀ w = a * rH B w * (q w • a⁻¹) := ha w
  have hb' : rQ C₀ w = b * rQ C w * (q w • b⁻¹) := hb w
  rw [div_eq_iff_eq_mul, ← (eq_div_iff_mul_eq'.mp h), ha', hb', mul_inv, smul_mul']
  ac_rfl

end Langlands.Endoscopy.Cover
