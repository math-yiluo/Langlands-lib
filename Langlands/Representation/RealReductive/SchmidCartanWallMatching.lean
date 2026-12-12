import Langlands.Representation.RealReductive.ExponentialIndependence
import Langlands.Representation.RealReductive.SchmidSplitCartanMatching
import Mathlib.Algebra.Module.Submodule.Union

/-! # Extracting the matching coefficients from a Cartan wall -/

noncomputable section

set_option autoImplicit false

open Filter
open scoped BigOperators Topology
open Classical

namespace Langlands.RealReductive

variable {W V : Type*} [Fintype W] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The boundary exponential sum with the exponents restricted to the common Cartan wall. -/
def schmidCartanWallExpansion (weight : W → V →ₗ[ℝ] ℂ) (coeff : W → ℂ) (x : V) : ℂ :=
  ∑ w, coeff w * Complex.exp (weight w x)

private theorem exists_separating_wall_direction (weight : W → V →ₗ[ℝ] ℂ) :
    ∃ Y : V, ∀ j k, weight j Y = weight k Y ↔ weight j = weight k := by
  let D := {p : W × W // weight p.1 ≠ weight p.2}
  let K (p : D) : Submodule ℝ V := (weight p.val.1 - weight p.val.2).ker
  have hK (p : D) : K p ≠ ⊤ := by
    intro hp
    exact p.property (sub_eq_zero.mp (LinearMap.ker_eq_top.mp hp))
  obtain ⟨Y, hY⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K hK
  refine ⟨Y, fun j k => ⟨fun h => ?_, fun h => congrArg (fun ℓ : V →ₗ[ℝ] ℂ => ℓ Y) h⟩⟩
  by_contra hne
  exact hY ⟨(j, k), hne⟩ (LinearMap.mem_ker.mpr (sub_eq_zero.mpr h))

/-- Equality on a nonempty open subset of the wall determines the sum of coefficients
at each weight, including when several of the weights coincide. -/
theorem schmidCartanWallExpansion_fiber_sum_eq_of_eqOn
    (weight : W → V →ₗ[ℝ] ℂ) (c d : W → ℂ) {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (heq : Set.EqOn (schmidCartanWallExpansion weight c) (schmidCartanWallExpansion weight d) U)
    (j : W) :
    ∑ k ∈ Finset.univ.filter (fun k => weight k = weight j), c k =
      ∑ k ∈ Finset.univ.filter (fun k => weight k = weight j), d k := by
  obtain ⟨X₀, hX₀⟩ := hne
  obtain ⟨Y, hY⟩ := exists_separating_wall_direction weight
  let line (t : ℝ) := X₀ + t • Y
  have hline : Tendsto line (𝓝[≠] (0 : ℝ)) (𝓝 X₀) := by
    have hc : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
    simpa [line] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ))
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, line t ∈ U :=
    hline.eventually (hU.mem_nhds hX₀)
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ∑ k, ((c k - d k) * Complex.exp (weight k X₀)) *
        Complex.exp ((t : ℂ) * weight k Y) = 0 := by
    filter_upwards [hnear] with t ht
    have h := sub_eq_zero.mpr (heq ht)
    unfold schmidCartanWallExpansion at h
    rw [← Finset.sum_sub_distrib] at h
    simpa only [line, map_add, map_smul, Complex.real_smul, Complex.exp_add, ← sub_mul, mul_assoc]
      using h
  have hsum := Langlands.sum_filter_eq_zero_of_eventually_exp_sum_eq_zero (fun k => weight k Y)
    (fun k => (c k - d k) * Complex.exp (weight k X₀)) he (weight j Y)
  simp_rw [hY] at hsum
  have hfactor :
      (∑ k ∈ Finset.univ.filter (fun k => weight k = weight j), (c k - d k)) *
        Complex.exp (weight j X₀) = 0 := by
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  exact (mul_eq_zero.mp hfactor).resolve_right (Complex.exp_ne_zero _)

/-- Distinct linear wall weights give independent exponentials on an open wall patch. -/
theorem linearIndependent_exp_wall
    (weight : W → V →ₗ[ℝ] ℂ) (hinj : Function.Injective weight)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    LinearIndependent ℂ (fun w (x : U) => Complex.exp (weight w x)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
  have heq : Set.EqOn (schmidCartanWallExpansion weight c)
      (schmidCartanWallExpansion weight (fun _ => 0)) U := by
    intro x hx
    have he := congrFun hc (⟨x, hx⟩ : U)
    simpa [schmidCartanWallExpansion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he
  have hsum := schmidCartanWallExpansion_fiber_sum_eq_of_eqOn weight c (fun _ => 0) hU hne heq j
  have hfilter : Finset.univ.filter (fun k => weight k = weight j) = {j} := by
    ext k
    simp [hinj.eq_iff]
  simpa [hfilter] using hsum

/-- In the regular rank-one comparison, a wall fiber consists of a Weyl index and its
reflected partner. Equality of the unsigned wall sums gives the two-term matching equation. -/
theorem schmidCartanWallExpansion_pair_sum_eq_of_eqOn
    (weight : W → V →ₗ[ℝ] ℂ) (s : W → W) (hs : ∀ j, j ≠ s j)
    (hpair : ∀ j k, weight k = weight j ↔ k = j ∨ k = s j)
    (c d : W → ℂ) {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (heq : Set.EqOn (schmidCartanWallExpansion weight c) (schmidCartanWallExpansion weight d) U)
    (j : W) : c j + c (s j) = d j + d (s j) := by
  have hsum := schmidCartanWallExpansion_fiber_sum_eq_of_eqOn weight c d hU hne heq j
  have hfilter : Finset.univ.filter (fun k => weight k = weight j) = {j, s j} := by
    ext k
    simp [hpair]
  simpa [hfilter, Finset.sum_pair (hs j)] using hsum

/-- The boundary equality on an open wall patch and polynomial growth on the
split ray determine the regular split-Cartan expansion there. -/
theorem schmidSplitCartanExpansion_eq_numerator_of_wall
    {E : Type*} (weyl : Finset W) (positive : Finset E) (root : W → E) (sign : W → ℂ)
    (s : Equiv.Perm W) (hs : Function.Involutive s)
    (rate : W → ℝ) (weight : W → V →ₗ[ℝ] ℂ) (coeff : W → ℂ)
    (hsrate : ∀ w, rate (s w) = -rate w) (hregular : ∀ w, rate w ≠ 0)
    (hsign : ∀ w, sign w * sign w = 1) (hsign_reflect : ∀ w, sign (s w) = -sign w)
    (hside : ∀ w ∈ weyl, root w ∈ positive ↔ rate w < 0)
    (hpair : ∀ j k, weight k = weight j ↔ k = j ∨ k = s j)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hboundary : Set.EqOn (schmidCartanWallExpansion weight (fun w => sign w * coeff w))
      (schmidCartanWallExpansion weight (fun w => if w ∈ weyl then 1 else 0)) U)
    (hgrowth : ∀ x : U, ∃ (C : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖schmidSplitCartanExpansion rate (fun w (y : U) => weight w y) coeff x t‖ ≤ C * t ^ n)
    (x : U) (t : ℝ) :
    schmidSplitCartanExpansion rate (fun w (y : U) => weight w y) coeff x t =
      schmidSplitCartanNumerator weyl positive root sign
        (fun w => weight w x + (rate w * t : ℝ))
        (fun w => weight (s w) x + (rate (s w) * t : ℝ)) := by
  let b (w : W) : ℂ := if w ∈ weyl then sign w else 0
  have hb (w : W) : sign w * b w = if w ∈ weyl then 1 else 0 := by
    by_cases hw : w ∈ weyl <;> simp [b, hw, hsign]
  have hfix (w : W) : w ≠ s w := by
    intro he
    exact hregular w (CharZero.eq_neg_self_iff.mp ((congrArg rate he).trans (hsrate w)))
  have hmatch (w : W) : coeff w - coeff (s w) = b w - b (s w) := by
    have hw := schmidCartanWallExpansion_pair_sum_eq_of_eqOn weight s hfix hpair
      (fun j => sign j * coeff j) (fun j => sign j * b j) hU hne
      (by simpa only [hb] using hboundary) w
    have hs₀ : sign w ≠ 0 := by
      intro hz
      simpa [hz] using hsign w
    apply mul_left_cancel₀ hs₀
    simpa only [hsign_reflect, neg_mul, ← sub_eq_add_neg, ← mul_sub] using hw
  have hsep (a : ℝ) : LinearIndependent ℂ
      (fun w : {w : W // rate w = a} => fun y : U => Complex.exp (weight w y)) := by
    apply linearIndependent_exp_wall (fun w : {w : W // rate w = a} => weight w) _ hU hne
    intro j k he
    rcases (hpair j k).mp he.symm with hk | hk
    · exact Subtype.ext hk.symm
    · have hrate := (congrArg rate hk).trans (hsrate j)
      rw [k.property, j.property] at hrate
      exact (hregular j (j.property.trans (CharZero.eq_neg_self_iff.mp hrate))).elim
  exact schmidSplitCartanExpansion_eq_numerator weyl positive root sign s hs rate
    (fun w (y : U) => weight w y) coeff hsrate hregular hside hsep hmatch hgrowth x t

end Langlands.RealReductive
