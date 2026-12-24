import Langlands.Stabilization.Geometric.LeviTraceReduction

/-! # Support of the terms outside a given global Levi orbit -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GMFamily Langlands.GroupScheme MulAction
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric
namespace CuspidalFamily

variable {ι Λ : Type*} (C : CuspidalFamily ι Λ) (M : Λ) (rank : Λ → ℕ)
    (S : Λ → Finset ι) (g : ∀ i, C.H i) (L : Λ)

/-- A weighted place of `L` must leave every other cuspidal factor at a
local Levi containing a conjugate of the localization of `M`. -/
def possible : Prop :=
  rank M ≤ rank L ∧ ∃ v ∈ S L, ∀ j, j ≠ v → g j ∈ C.spaces j → C.contains j (C.atPlace j L)

theorem possible_of_ne [Fintype ι] {u : ι} {principal : Prop} (D : PlaceFactors ι)
    (hf : C.Factors g L D) (hl : rank L < rank M → D.LowerComparison u principal)
    (hv : ∀ v ∉ S L, D.term v = 0) {v : ι} (hn : D.term v ≠ 0) : C.possible M rank S g L := by
  refine ⟨le_of_not_gt fun h => hn ?_, v, Classical.byContradiction fun h => hn (hv v h), ?_⟩
  · obtain ⟨hu, hw⟩ := hl h
    by_cases active : principal → v = u
    · exact D.term_zero_of_weighted (hw v active)
    push Not at active
    exact D.term_zero_of_other active.2.symm (hu active.1)
  intro j hj hg
  by_contra hc
  obtain ⟨e, he⟩ := hf j
  refine hn (D.term_zero_of_other hj ?_)
  rw [he, mem_cuspidal.mp hg _ hc, map_zero]

variable (W : Type*) [Group W] [MulAction W Λ]

/-- At this place every local containment outside the orbit implies a
strict decrease of the global induction parameter. -/
def detects (j : ι) : Prop :=
  ∀ N ∉ orbit W M, C.contains j (C.atPlace j N) → rank N < rank M

theorem detects_of_local_rank (j : ι) (localRank : Λ → ℕ)
    (hM : localRank M = rank M) (hL : ∀ N, rank N ≤ localRank N)
    (h : ∀ N ∉ orbit W M, C.contains j (C.atPlace j N) → localRank N < localRank M) :
    C.detects M rank W j := by
  intro N ho hc
  exact lt_of_le_of_lt (hL N) ((h N ho hc).trans_eq hM)

theorem not_possible_of_exclusion (h : rank M ≤ rank L → ∀ v ∈ S L,
    ∃ j, j ≠ v ∧ g j ∈ C.spaces j ∧ ¬ C.contains j (C.atPlace j L)) :
    ¬ C.possible M rank S g L := by
  rintro ⟨hr, v, hv, hc⟩
  obtain ⟨j, hj, hg, hn⟩ := h hr v hv
  exact hn (hc j hj hg)

theorem not_possible_of_two (ho : L ∉ orbit W M) {i j : ι} (hne : i ≠ j)
    (hi : g i ∈ C.spaces i) (hj : g j ∈ C.spaces j)
    (di : C.detects M rank W i) (dj : C.detects M rank W j) : ¬C.possible M rank S g L := by
  rintro ⟨hr, v, _, hc⟩
  by_cases h : i = v
  · exact (not_lt_of_ge hr) (dj L ho (hc j (h ▸ hne.symm) hj))
  exact (not_lt_of_ge hr) (di L ho (hc i h hi))

end CuspidalFamily

namespace ParabolicTerms
open PlaceFactors

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)
    (M : P.Levi) (W : Type s) [Group W] [Fintype W] [MulAction W P.Levi]

/-- Original Weyl ratios on the remaining semistandard Levi subgroups. -/
def remainder (possible : P.Levi → Prop) (J : P.Levi → ℂ) : ℂ :=
  ∑ L, if L ∉ orbit W M ∧ possible L then P.weylRatio L * J L else 0

omit [Fintype W] in
theorem remainder_zero (possible : P.Levi → Prop) (J : P.Levi → ℂ)
    (h : ∀ L ∉ orbit W M, ¬possible L) : P.remainder M W possible J = 0 := by
  refine Finset.sum_eq_zero fun L _ => ite_eq_right ?_
  exact fun hp => h L hp.1 hp.2

variable {W} (orders : P.OrbitOrders M W)

include orders in
theorem orbit_add_remainder (possible : P.Levi → Prop) (J : P.Levi → ℂ)
    (horb : ∀ L ∈ orbit W M, J L = J M)
    (hoff : ∀ L ∉ orbit W M, ¬possible L → J L = 0) :
    ∑ L, P.weylRatio L * J L = (orders.relativeOrder : ℂ)⁻¹ * J M + P.remainder M W possible J := by
  let K := fun L => if L ∈ orbit W M then J L else 0
  have hK : ∀ L ∈ orbit W M, K L = K M := by
    intro L hl
    simp only [K, ite_eq_left hl, ite_eq_left (mem_orbit_self M), horb L hl]
  have h0 : ∀ L ∉ orbit W M, K L = 0 := fun _ h => ite_eq_right h
  have hm : K M = J M := ite_eq_left (mem_orbit_self M)
  have hw := P.orbit_weight M orders K hK h0
  rw [hm] at hw
  rw [← hw, remainder, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hL : L ∈ orbit W M
  · simp [K, hL]
  by_cases hp : possible L
  · simp [K, hL, hp]
  simp [K, hL, hp, hoff L hL hp]

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (R : Finset A) (a : P.Levi → Submodule ℝ A) (m : ∀ L, (P.term L).M.Index)
    (C : CuspidalFamily V P.Levi) (g : ∀ v, C.H v)

/-- Rank, descent and the ordinary factors restrict the support of the remainder. -/
def possible : P.Levi → Prop :=
  C.possible M (fun L => relativeRank R (a L)) (fun L => P.places L (m L)) g

variable (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (hr : RelativeHeightSurjectivity.{u}) (o : V) (p : MultilinearMap ℂ C.H TV.space)
    (hR : IsRootSet R) (ha : ∀ L, IsLeviSpace R (a L)) (hp : ∀ L, a L ≠ centralSpace R)

omit [FiniteDimensional ℝ A] in
include hr in
theorem sum_zero_of_not_possible (L : P.Levi) (hn : ¬ P.possible M R a m C g L)
    (D : PlaceFactors V) {u : V} {principal : Prop} (hf : C.Factors g L D)
    (hl : relativeRank R (a L) < relativeRank R (a M) → D.LowerComparison u principal)
    (hv : LocalComparison ((P.term L).embedding.map (m L)) B D u principal) :
    ∑ v, D.term v = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  by_contra h
  exact hn (C.possible_of_ne M (fun N => relativeRank R (a N)) (fun N => P.places N (m N))
    g L D hf hl (hv.omitted (P.relative_surjective L (m L) hr)) h)

include orders hr hR ha hp in
theorem sub_par_remainder (hf : P.FiniteAt (p g))
    (hc : ∀ L γ, (P.term L).coefficients.aEnd γ = (P.term L).coefficients.a γ)
    (horb : ∀ L ∈ orbit W M, (∑ᶠ γ, P.differenceTerm L (p g) γ) = ∑ᶠ γ, P.differenceTerm M (p g) γ)
    (D : ∀ L, (P.term L).basis.Γ → PlaceFactors V)
    (hs : ∀ L γ, (D L γ).DifferenceInput o R (a L) ((P.term L).weighted γ (p g))
      ((P.term L).endoscopicWeighted γ (p g)))
    (hfac : ∀ L γ, C.Factors g L (D L γ))
    (hl : ∀ L, relativeRank R (a L) < relativeRank R (a M) →
      ∀ γ, (D L γ).LowerComparison o False)
    (hv : ∀ L γ, LocalComparison ((P.term L).embedding.map (m L)) B (D L γ) o False) :
    P.endoscopicPar (p g) - P.invariantPar (p g) =
      (orders.relativeOrder : ℂ)⁻¹ * (∑ᶠ γ, P.differenceTerm M (p g) γ) +
        P.remainder M W (P.possible M R a m C g) (fun L => ∑ᶠ γ, P.differenceTerm L (p g) γ) := by
  rw [P.sub_par_eq_sum (p g) hf hc]
  refine P.orbit_add_remainder M orders _ _ horb fun L _ hn => ?_
  refine finsum_eq_zero_of_forall_eq_zero fun γ => mul_eq_zero_of_right _ ?_
  rw [(hs L γ).expand hR (ha L) (hp L)]
  exact P.sum_zero_of_not_possible M R a m C g B hr L hn _ (hfac L γ) (fun h => hl L h γ) (hv L γ)

include orders hr hR ha hp in
theorem stablePar_remainder (u : V) (principal : ∀ L, (P.term L).Endo → Prop)
    (horb : ∀ L ∈ orbit W M, P.stableBlock L (p g) = P.stableBlock M (p g))
    (D : ∀ L (e : (P.term L).Endo), ↥((P.term L).endo e).basis.Δ → PlaceFactors V)
    (hs : ∀ L e δ, (D L e δ).StableInput o R (a L) u (principal L e)
      (((P.term L).endo e).stableWeighted δ (p g)))
    (hfac : ∀ L e δ, C.Factors g L (D L e δ))
    (hl : ∀ L, relativeRank R (a L) < relativeRank R (a M) →
      ∀ e δ, (D L e δ).LowerComparison u (principal L e))
    (hv : ∀ L e δ, LocalComparison ((P.term L).embedding.map (m L)) B (D L e δ) u (principal L e)) :
    P.stablePar (p g) = (orders.relativeOrder : ℂ)⁻¹ * P.stableBlock M (p g) +
      P.remainder M W (P.possible M R a m C g) (fun L => P.stableBlock L (p g)) := by
  refine P.orbit_add_remainder M orders _ (fun L => P.stableBlock L (p g)) horb fun L _ hn => ?_
  refine Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _ ?_
  refine finsum_eq_zero_of_forall_eq_zero fun δ => mul_eq_zero_of_right _ ?_
  rw [(hs L e δ).expand hR (ha L) (hp L)]
  exact P.sum_zero_of_not_possible M R a m C g B hr L hn _ (hfac L e δ)
    (fun h => hl L h e δ) (hv L e δ)

end ParabolicTerms
end Langlands.Stabilization.Geometric
