import Langlands.Shimura.Unitary.HarrisUnitaryConstituentClosure
import Langlands.Shimura.Unitary.HarrisUnitaryGeneration
import Langlands.Shimura.Unitary.HarrisUnitaryConstituentDensityStatement
import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaInputs

/-!
# Irreducibility of the compact-finite constituents

Let `H` be a nonzero, topologically irreducible, closed invariant subspace of a
square-integrable realization `L` of `L²(Δ \ G¹)`, and `V = harrisUnitaryConstituent L H`.
Assuming that the image of `V` is dense in `H` (`HarrisUnitaryConstituentDenseStatement`), this
file proves that `V` is an irreducible `(𝔤, K)`-module
(`isIrreducibleGKModule_harrisUnitaryConstituent_of_dense`), and hence, with the admissibility
of `HarrisUnitaryConstituentAdmissible`, derives `HarrisUnitaryHarishChandraStatement` from the
density statement (`harrisUnitaryHarishChandra_of_dense`).

Let `M ⊆ V` be stable under `K` and the Lie action, `W` the closure of its image in `L²` and `P`
the orthogonal projection onto `W`.

1. *Weak relation on `V`.* For `X` in the real form and `f, g ∈ V`,
   `⟪P (π X f), g⟫ + ⟪P f, π X g⟫ = 0`, because `P` maps `V` into `M`
   (`starProjection_closure_map_mem`) and `π X` is skew (`inner_starProjection_skew_add`).
2. *Extension.* The relation extends to all smooth `f, g` with class in `H`, by approximation in
   the graph norm (`exists_constituent_graph_approx`, `inner_add_eq_zero_of_graph_approx`).
3. *Integration.* Along `t ↦ exp(t X)` the coefficient `⟪P R(exp tX) f, R(exp tX) g⟫` has zero
   derivative, hence is constant; so `P` commutes with `R(exp tX)` on `H`
   (`starProjection_apply_comm_of_inner`), and `W` is invariant under every exponential.
4. *Generation.* `W` is invariant under `K` and the exponentials, hence under `G¹`
   (`harrisUnitaryGroup_eq_top_of_compact_exp`). By irreducibility `W = 0` or `W = H`; in the
   second case `M = V` by closure recovery.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

/-! ## Hilbert space lemmas -/

section Generic

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] (ι : E →ₗ[ℂ] F)

/-- **Weak relation.** Let `T` be skew for the inner product pulled back along `ι`, `M` a
`T`-stable subspace and `P` the orthogonal projection onto the closure of `ι(M)`. If `P` maps
`ι f` and `ι g` into `ι(M)`, then `⟪P ι(T f), ι g⟫ + ⟪P ι f, ι(T g)⟫ = 0`. -/
theorem inner_starProjection_skew_add (T : Module.End ℂ E)
    (hT : ∀ f g, ⟪ι (T f), ι g⟫_ℂ = -⟪ι f, ι (T g)⟫_ℂ) {M : Submodule ℂ E}
    (hM : ∀ m ∈ M, T m ∈ M) [(M.map ι).topologicalClosure.HasOrthogonalProjection]
    {f g : E} (hf : (M.map ι).topologicalClosure.starProjection (ι f) ∈ M.map ι)
    (hg : (M.map ι).topologicalClosure.starProjection (ι g) ∈ M.map ι) :
    ⟪(M.map ι).topologicalClosure.starProjection (ι (T f)), ι g⟫_ℂ +
      ⟪(M.map ι).topologicalClosure.starProjection (ι f), ι (T g)⟫_ℂ = 0 := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  have hTa : ι (T a) ∈ (M.map ι).topologicalClosure :=
    Submodule.le_topologicalClosure _ ⟨T a, hM a ha, rfl⟩
  have hTb : ι (T b) ∈ (M.map ι).topologicalClosure :=
    Submodule.le_topologicalClosure _ ⟨T b, hM b hb, rfl⟩
  have e1 : ⟪ι f, ι (T b)⟫_ℂ =
      ⟪(M.map ι).topologicalClosure.starProjection (ι f), ι (T b)⟫_ℂ := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hTb]
  have e2 : ⟪ι (T a), ι g⟫_ℂ =
      ⟪ι (T a), (M.map ι).topologicalClosure.starProjection (ι g)⟫_ℂ := by
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hTa]
  have h1 : ⟪(M.map ι).topologicalClosure.starProjection (ι (T f)), ι g⟫_ℂ =
      -⟪ι a, ι (T b)⟫_ℂ := by
    rw [Submodule.inner_starProjection_left_eq_right, ← hgb, hT, e1, ← hfa]
  have h2 : ⟪(M.map ι).topologicalClosure.starProjection (ι f), ι (T g)⟫_ℂ =
      ⟪ι a, ι (T b)⟫_ℂ := by
    have e3 : ⟪ι a, ι (T g)⟫_ℂ = -⟪ι (T a), ι g⟫_ℂ := by rw [hT, neg_neg]
    rw [← hfa, e3, e2, ← hgb, hT, neg_neg]
  rw [h1, h2, neg_add_cancel]

/-- **Extension by graph-norm approximation.** If the form
`(f, g) ↦ ⟪P ι(T f), ι g⟫ + ⟪P ι f, ι(T g)⟫` vanishes on `V × V` and every element of `S` is
approximated by elements of `V` in the graph norm of `T`, the form vanishes on `S × S`. -/
theorem inner_add_eq_zero_of_graph_approx (T : Module.End ℂ E) (P : F →L[ℂ] F) {V S : Set E}
    (hV : ∀ v ∈ V, ∀ w ∈ V, ⟪P (ι (T v)), ι w⟫_ℂ + ⟪P (ι v), ι (T w)⟫_ℂ = 0)
    (happrox : ∀ z ∈ S, ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ V, ‖ι z - ι v‖ ≤ ε ∧ ‖ι (T z) - ι (T v)‖ ≤ ε)
    {f g : E} (hf : f ∈ S) (hg : g ∈ S) :
    ⟪P (ι (T f)), ι g⟫_ℂ + ⟪P (ι f), ι (T g)⟫_ℂ = 0 := by
  have hseq : ∀ z ∈ S, ∃ v : ℕ → E, (∀ j, v j ∈ V) ∧
      Tendsto (fun j => ι (v j)) atTop (𝓝 (ι z)) ∧
      Tendsto (fun j => ι (T (v j))) atTop (𝓝 (ι (T z))) := by
    intro z hz
    choose v hvV hv1 hv2 using fun j : ℕ =>
      happrox z hz (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat
    refine ⟨v, hvV, ?_, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_sub_rev]
      exact hv1 j
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_sub_rev]
      exact hv2 j
  obtain ⟨v, hvV, hv1, hv2⟩ := hseq f hf
  obtain ⟨w, hwV, hw1, hw2⟩ := hseq g hg
  have hlim : Tendsto (fun j => ⟪P (ι (T (v j))), ι (w j)⟫_ℂ + ⟪P (ι (v j)), ι (T (w j))⟫_ℂ)
      atTop (𝓝 (⟪P (ι (T f)), ι g⟫_ℂ + ⟪P (ι f), ι (T g)⟫_ℂ)) :=
    (((P.continuous.tendsto _).comp hv2).inner hw1).add
      (((P.continuous.tendsto _).comp hv1).inner hw2)
  have h0 : (fun j => ⟪P (ι (T (v j))), ι (w j)⟫_ℂ + ⟪P (ι (v j)), ι (T (w j))⟫_ℂ) =
      fun _ => 0 := funext fun j => hV _ (hvV j) _ (hwV j)
  rw [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Commutation from invariant coefficients.** Let `U` be a unitary operator with right
inverse `U'`, both preserving a closed subspace `H`, and `P` the orthogonal projection onto a
subspace `W ≤ H`. If `⟪P (U a), U b⟫ = ⟪P a, b⟫` for `a, b` in a set whose closure contains `H`,
then `P (U x) = U (P x)` for every `x ∈ H`. -/
theorem starProjection_apply_comm_of_inner (H W : Submodule ℂ F) [W.HasOrthogonalProjection]
    (hWH : W ≤ H) (U U' : F →L[ℂ] F) (hU : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ)
    (hUU' : ∀ z, U (U' z) = z) (hUH : ∀ x ∈ H, U x ∈ H) (hU'H : ∀ x ∈ H, U' x ∈ H)
    {A : Set F} (hA : (H : Set F) ⊆ closure A)
    (hcoef : ∀ a ∈ A, ∀ b ∈ A, ⟪W.starProjection (U a), U b⟫_ℂ = ⟪W.starProjection a, b⟫_ℂ)
    {x : F} (hx : x ∈ H) : W.starProjection (U x) = U (W.starProjection x) := by
  have hcont : ∀ y : F, Continuous fun a => ⟪W.starProjection (U a), y⟫_ℂ :=
    fun y => ((W.starProjection.comp U).continuous).inner continuous_const
  have hcont' : ∀ y : F, Continuous fun a => ⟪W.starProjection a, y⟫_ℂ :=
    fun y => W.starProjection.continuous.inner continuous_const
  have h1 : ∀ b ∈ A, ∀ a ∈ closure A, ⟪W.starProjection (U a), U b⟫_ℂ =
      ⟪W.starProjection a, b⟫_ℂ := by
    intro b hb
    exact Set.EqOn.closure (fun a ha => hcoef a ha b hb) (hcont (U b)) (hcont' b)
  have h2 : ∀ a ∈ closure A, ∀ b ∈ closure A, ⟪W.starProjection (U a), U b⟫_ℂ =
      ⟪W.starProjection a, b⟫_ℂ := by
    intro a ha
    exact Set.EqOn.closure (fun b hb => h1 b hb a ha)
      (continuous_const.inner U.continuous) (continuous_const.inner continuous_id)
  set z := W.starProjection (U x) - U (W.starProjection x)
  have hzH : z ∈ H :=
    H.sub_mem (hWH (W.starProjection_apply_mem _)) (hUH _ (hWH (W.starProjection_apply_mem _)))
  have hz : ⟪z, z⟫_ℂ = 0 := by
    have hy := hA (hU'H z hzH)
    have e := h2 x (hA hx) (U' z) hy
    rw [hUU'] at e
    calc ⟪z, z⟫_ℂ = ⟪W.starProjection (U x), z⟫_ℂ - ⟪U (W.starProjection x), z⟫_ℂ :=
          inner_sub_left _ _ _
      _ = ⟪W.starProjection x, U' z⟫_ℂ - ⟪U (W.starProjection x), U (U' z)⟫_ℂ := by
          rw [e, hUU']
      _ = 0 := by rw [hU, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end Generic

open Langlands.Archimedean Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I

variable {Δ : Subgroup (HarrisUnitaryGroup n I d)}

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "R∞" => harrisUnitarySmoothCompactAction n I d Δ
local notation "Yf" => harrisUnitarySquareFamilyFin n I d

local instance harrisUnitaryConstituentIrreducibleAddCommGroup : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

variable {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)}

/-! ## Integration along one-parameter subgroups -/

/-- **Constant coefficients.** If a bounded operator `P` satisfies the weak relation
`⟪P (π X f), g⟫ + ⟪P f, π X g⟫ = 0` for all smooth `f, g` with class in an invariant subspace
`H`, then `⟪P R(exp tX) f, R(exp tX) g⟫ = ⟪P f, g⟫` for such `f, g` and all `t`. -/
theorem inner_rightAction_realCurve_eq [CompactSpace Q]
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) {X : 𝔤¹}
    (hX : X ∈ harrisUnitaryRealForm n I d) (P : Lp ℂ 2 L.measure →L[ℂ] Lp ℂ 2 L.measure)
    (hΦ : ∀ f g : S∞, L.smoothEmbedding f ∈ H → L.smoothEmbedding g ∈ H →
      ⟪P (L.smoothEmbedding (π X f)), L.smoothEmbedding g⟫_ℂ +
        ⟪P (L.smoothEmbedding f), L.smoothEmbedding (π X g)⟫_ℂ = 0)
    {f g : S∞} (hf : L.smoothEmbedding f ∈ H) (hg : L.smoothEmbedding g ∈ H) (t : ℝ) :
    ⟪P (L.rightAction (harrisUnitaryRealCurve X hX t) (L.smoothEmbedding f)),
        L.rightAction (harrisUnitaryRealCurve X hX t) (L.smoothEmbedding g)⟫_ℂ =
      ⟪P (L.smoothEmbedding f), L.smoothEmbedding g⟫_ℂ := by
  let c := harrisUnitaryRealCurve X hX
  let φ : ℝ → ℂ := fun s =>
    ⟪P (L.rightAction (c s) (L.smoothEmbedding f)), L.rightAction (c s) (L.smoothEmbedding g)⟫_ℂ
  have hderiv : ∀ s, HasDerivAt φ 0 s := by
    intro s
    rw [hasDerivAt_iff_tendsto_slope_zero]
    set fs := harrisUnitarySmoothRightAction n I d Δ (c s) f
    set gs := harrisUnitarySmoothRightAction n I d Δ (c s) g
    have hfs : L.smoothEmbedding fs = L.rightAction (c s) (L.smoothEmbedding f) :=
      L.smoothEmbedding_equivariant _ _
    have hgs : L.smoothEmbedding gs = L.rightAction (c s) (L.smoothEmbedding g) :=
      L.smoothEmbedding_equivariant _ _
    have hfsH : L.smoothEmbedding fs ∈ H := hfs ▸ hHi _ _ hf
    have hgsH : L.smoothEmbedding gs ∈ H := hgs ▸ hHi _ _ hg
    have heq : ∀ t : ℝ, t⁻¹ • (φ (s + t) - φ s) =
        ⟪P ((t : ℂ)⁻¹ • (L.rightAction (c t) (L.smoothEmbedding fs) - L.smoothEmbedding fs)),
            L.rightAction (c t) (L.smoothEmbedding gs)⟫_ℂ +
          ⟪P (L.smoothEmbedding fs),
            (t : ℂ)⁻¹ • (L.rightAction (c t) (L.smoothEmbedding gs) -
              L.smoothEmbedding gs)⟫_ℂ := by
      intro t
      have hc : c (s + t) = c t * c s := by
        rw [add_comm]
        exact harrisUnitaryRealCurve_add hX t s
      have hR : ∀ x, L.rightAction (c (s + t)) x = L.rightAction (c t) (L.rightAction (c s) x) := by
        intro x
        rw [hc, map_mul]
        rfl
      have hconj' : (starRingEnd ℂ) ((t : ℂ)⁻¹) = (t : ℂ)⁻¹ := by
        rw [map_inv₀, Complex.conj_ofReal]
      simp only [φ, hR, ← hfs, ← hgs, map_smul, map_sub, inner_smul_left, inner_smul_right,
        hconj', inner_sub_left, inner_sub_right, Complex.real_smul, Complex.ofReal_inv]
      ring
    have hb : Tendsto (fun t : ℝ => L.rightAction (c t) (L.smoothEmbedding gs)) (𝓝[≠] 0)
        (𝓝 (L.smoothEmbedding gs)) := by
      have hcont : Continuous (fun t : ℝ => L.rightAction (c t) (L.smoothEmbedding gs)) :=
        (L.orbit_continuous _).comp (continuous_harrisUnitaryRealCurve hX)
      have h0 := hcont.tendsto 0
      simp only [c, harrisUnitaryRealCurve_zero, map_one, one_apply_eq_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hlim := (Filter.Tendsto.inner (𝕜 := ℂ) ((P.continuous.tendsto _).comp
      (tendsto_rightAction_slope hπ hX L fs)) hb).add
      (Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := P (L.smoothEmbedding fs)))
        (tendsto_rightAction_slope hπ hX L gs))
    rw [hΦ fs gs hfsH hgsH] at hlim
    exact hlim.congr fun t => (heq t).symm
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  simpa [φ, c, harrisUnitaryRealCurve_zero] using hconst

/-! ## The weak relation and invariance of the closure -/

/-- **Weak Lie relation.** Let `M` be a subspace of the constituent stable under `K` and the Lie
action, `P` the orthogonal projection onto the closure of its image, and assume that the image
of the constituent is dense in `H`. Then for every `Y` in the real Lie model and all smooth `f, g`
with class in `H`, `⟪P (π Y f), g⟫ + ⟪P f, π Y g⟫ = 0`. -/
theorem inner_starProjection_lie_add_eq_zero [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
    (hdense : H ≤ ((harrisUnitaryConstituent L H).map L.smoothEmbedding).topologicalClosure)
    {M : Submodule ℂ S∞} (hMV : M ≤ harrisUnitaryConstituent L H)
    (hMK : ∀ k : harrisUnitaryCompact n I d, ∀ m ∈ M, R∞ k m ∈ M)
    (hMπ : ∀ X : 𝔤¹, ∀ m ∈ M, π X m ∈ M)
    [(M.map L.smoothEmbedding).topologicalClosure.HasOrthogonalProjection] (Y : 𝔤₀)
    {f g : S∞} (hf : L.smoothEmbedding f ∈ H) (hg : L.smoothEmbedding g ∈ H) :
    ⟪(M.map L.smoothEmbedding).topologicalClosure.starProjection
        (L.smoothEmbedding (π (harrisUnitaryLieModelInclusion n I d Y) f)),
        L.smoothEmbedding g⟫_ℂ +
      ⟪(M.map L.smoothEmbedding).topologicalClosure.starProjection (L.smoothEmbedding f),
        L.smoothEmbedding (π (harrisUnitaryLieModelInclusion n I d Y) g)⟫_ℂ = 0 := by
  have hX := harrisUnitaryLieModelInclusion_mem_realForm (n := n) (I := I) (d := d) Y
  have hskew : ∀ a b : S∞,
      ⟪L.smoothEmbedding (π (harrisUnitaryLieModelInclusion n I d Y) a), L.smoothEmbedding b⟫_ℂ =
        -⟪L.smoothEmbedding a,
          L.smoothEmbedding (π (harrisUnitaryLieModelInclusion n I d Y) b)⟫_ℂ :=
    fun a b => eq_neg_of_add_eq_zero_left (inner_smoothEmbedding_lie_add hπ hX L a b)
  refine inner_add_eq_zero_of_graph_approx L.smoothEmbedding
    (π (harrisUnitaryLieModelInclusion n I d Y))
    (M.map L.smoothEmbedding).topologicalClosure.starProjection
    (V := (harrisUnitaryConstituent L H : Set S∞))
    (S := {z : S∞ | L.smoothEmbedding z ∈ H}) ?_ ?_ hf hg
  · intro v hv w hw
    exact inner_starProjection_skew_add L.smoothEmbedding _ hskew (hMπ _)
      (starProjection_closure_map_mem hn hπ L hHc hHi hH0 hHirr hMV hMK hv)
      (starProjection_closure_map_mem hn hπ L hHc hHi hH0 hHirr hMV hMK hw)
  · intro z hz ε hε
    obtain ⟨C, hC, hCb⟩ := exists_norm_realRightAction_sq_le L Y
    have hC1 : 0 < C + 1 := by linarith
    have hη : 0 < ε / (C + 1) := div_pos hε hC1
    obtain ⟨v, hv, hv1, hv2⟩ := exists_constituent_graph_approx hn hπ L hHc hHi hH0 hHirr hdense
      hz hη
    refine ⟨v, hv, hv1.trans (div_le_self hε.le (by linarith)), ?_⟩
    rw [← map_sub, ← map_sub, ← harrisUnitaryRealRightAction_eq_lie hπ]
    have hsq := (hCb (z - v)).trans (mul_le_mul_of_nonneg_left hv2 hC)
    have hCη : C * (ε / (C + 1)) ^ 2 ≤ ε ^ 2 := by
      have e : ε / (C + 1) * (C + 1) = ε := div_mul_cancel₀ ε hC1.ne'
      have h0 : 0 ≤ ε / (C + 1) := hη.le
      nlinarith [sq_nonneg (ε / (C + 1)), mul_nonneg hC h0]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp (hsq.trans hCη)

/-- **Invariance under exponentials.** Under the hypotheses of
`inner_starProjection_lie_add_eq_zero`, the closure of the image of `M` is invariant under right
translation by every `exp(t Y)`. -/
theorem rightAction_exp_mem_closure [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
    (hdense : H ≤ ((harrisUnitaryConstituent L H).map L.smoothEmbedding).topologicalClosure)
    {M : Submodule ℂ S∞} (hMV : M ≤ harrisUnitaryConstituent L H)
    (hMK : ∀ k : harrisUnitaryCompact n I d, ∀ m ∈ M, R∞ k m ∈ M)
    (hMπ : ∀ X : 𝔤¹, ∀ m ∈ M, π X m ∈ M)
    [(M.map L.smoothEmbedding).topologicalClosure.HasOrthogonalProjection] (Y : 𝔤₀) (t : ℝ)
    {w : Lp ℂ 2 L.measure} (hw : w ∈ (M.map L.smoothEmbedding).topologicalClosure) :
    L.rightAction (harrisUnitaryExp n I d (t • Y)) w ∈
      (M.map L.smoothEmbedding).topologicalClosure := by
  have hX := harrisUnitaryLieModelInclusion_mem_realForm (n := n) (I := I) (d := d) Y
  let c := harrisUnitaryRealCurve (harrisUnitaryLieModelInclusion n I d Y) hX
  have hct : ∀ s : ℝ, c s = harrisUnitaryExp n I d (s • Y) := fun s => rfl
  have hWH : (M.map L.smoothEmbedding).topologicalClosure ≤ H :=
    Submodule.topologicalClosure_minimal _ (fun _ ⟨m, hm, hmx⟩ => hmx ▸ (hMV hm).1) hHc
  have hUU' : ∀ z, L.rightAction (c t) (L.rightAction (c (-t)) z) = z := by
    intro z
    have h0 : c t * c (-t) = 1 := by
      rw [← harrisUnitaryRealCurve_add hX, add_neg_cancel]
      exact harrisUnitaryRealCurve_zero hX
    change (L.rightAction (c t) * L.rightAction (c (-t))) z = z
    rw [← map_mul, h0, map_one]
    rfl
  have hA : (H : Set (Lp ℂ 2 L.measure)) ⊆
      closure {x | ∃ f : S∞, L.smoothEmbedding f ∈ H ∧ L.smoothEmbedding f = x} := by
    intro x hx
    have h1 := hdense hx
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h1
    refine closure_mono ?_ h1
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hf.1, rfl⟩
  have hcomm : ∀ x ∈ H, (M.map L.smoothEmbedding).topologicalClosure.starProjection
      (L.rightAction (c t) x) =
      L.rightAction (c t) ((M.map L.smoothEmbedding).topologicalClosure.starProjection x) := by
    intro x hx
    refine starProjection_apply_comm_of_inner H _ hWH (L.rightAction (c t))
      (L.rightAction (c (-t))) (L.inner_preserving _) hUU' (hHi _) (hHi _) hA ?_ hx
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    exact inner_rightAction_realCurve_eq hπ L hHi hX _
      (fun a b ha hb => inner_starProjection_lie_add_eq_zero hn hπ L hHc hHi hH0 hHirr hdense
        hMV hMK hMπ Y ha hb) hf hg t
  rw [← hct, ← Submodule.starProjection_eq_self_iff.mpr hw, ← hcomm _ (hWH hw)]
  exact Submodule.starProjection_apply_mem _ _

/-- **Invariance of the closure.** Under the hypotheses of
`inner_starProjection_lie_add_eq_zero`, the closure of the image of `M` is invariant under right
translation by every element of the norm-one group. -/
theorem rightAction_mem_closure [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
    (hdense : H ≤ ((harrisUnitaryConstituent L H).map L.smoothEmbedding).topologicalClosure)
    {M : Submodule ℂ S∞} (hMV : M ≤ harrisUnitaryConstituent L H)
    (hMK : ∀ k : harrisUnitaryCompact n I d, ∀ m ∈ M, R∞ k m ∈ M)
    (hMπ : ∀ X : 𝔤¹, ∀ m ∈ M, π X m ∈ M)
    [(M.map L.smoothEmbedding).topologicalClosure.HasOrthogonalProjection]
    (g : HarrisUnitaryGroup n I d) {w : Lp ℂ 2 L.measure}
    (hw : w ∈ (M.map L.smoothEmbedding).topologicalClosure) :
    L.rightAction g w ∈ (M.map L.smoothEmbedding).topologicalClosure := by
  let S : Subgroup (HarrisUnitaryGroup n I d) :=
    { carrier := {a | ∀ w ∈ (M.map L.smoothEmbedding).topologicalClosure,
        L.rightAction a w ∈ (M.map L.smoothEmbedding).topologicalClosure ∧
          L.rightAction a⁻¹ w ∈ (M.map L.smoothEmbedding).topologicalClosure}
      mul_mem' := fun {a b} ha hb w hw => by
        refine ⟨?_, ?_⟩
        · rw [map_mul]
          exact (ha _ (hb w hw).1).1
        · rw [mul_inv_rev, map_mul]
          exact (hb _ (ha w hw).2).2
      one_mem' := fun w hw => by
        simp only [inv_one, map_one]
        exact ⟨hw, hw⟩
      inv_mem' := fun {a} ha w hw => by
        refine ⟨(ha w hw).2, ?_⟩
        rw [inv_inv]
        exact (ha w hw).1 }
  have hKS : ∀ k : harrisUnitaryCompact n I d, ∀ w ∈ (M.map L.smoothEmbedding).topologicalClosure,
      L.rightAction (k : HarrisUnitaryGroup n I d) w ∈
        (M.map L.smoothEmbedding).topologicalClosure := by
    intro k w hw
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw ⊢
    refine map_mem_closure (L.rightAction _).continuous hw ?_
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨R∞ k m, hMK k m hm, L.smoothEmbedding_equivariant _ _⟩
  have hK : harrisUnitaryCompact n I d ≤ S := fun k hk w hw =>
    ⟨hKS ⟨k, hk⟩ w hw, hKS ⟨k, hk⟩⁻¹ w hw⟩
  have hexp : ∀ Y, harrisUnitaryExp n I d Y ∈ S := by
    intro Y w hw
    have hX := harrisUnitaryLieModelInclusion_mem_realForm (n := n) (I := I) (d := d) Y
    have h1 : harrisUnitaryExp n I d ((1 : ℝ) • Y) = harrisUnitaryExp n I d Y := by
      rw [one_smul]
    have hinv : (harrisUnitaryExp n I d Y)⁻¹ = harrisUnitaryExp n I d ((-1 : ℝ) • Y) := by
      rw [← h1]
      refine inv_eq_of_mul_eq_one_right ?_
      change harrisUnitaryRealCurve _ hX 1 * harrisUnitaryRealCurve _ hX (-1) = 1
      rw [← harrisUnitaryRealCurve_add hX, add_neg_cancel]
      exact harrisUnitaryRealCurve_zero hX
    refine ⟨?_, ?_⟩
    · rw [← h1]
      exact rightAction_exp_mem_closure hn hπ L hHc hHi hH0 hHirr hdense hMV hMK hMπ Y 1 hw
    · rw [hinv]
      exact rightAction_exp_mem_closure hn hπ L hHc hHi hH0 hHirr hdense hMV hMK hMπ Y (-1) hw
  have hS := harrisUnitaryGroup_eq_top_of_compact_exp hn S hK hexp
  have hg : g ∈ S := by rw [hS]; exact Subgroup.mem_top g
  exact (hg w hw).1

/-! ## Irreducibility -/

/-- **Irreducibility (conditional on density).** If the image of the constituent of a nonzero
topologically irreducible closed invariant subspace `H` is dense in `H`, then the constituent is
an irreducible `(𝔤, K)`-module. -/
theorem isIrreducibleGKModule_harrisUnitaryConstituent_of_dense [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
    (hdense : H ≤ ((harrisUnitaryConstituent L H).map L.smoothEmbedding).topologicalClosure) :
    IsIrreducibleGKModule
      (harrisUnitaryRestrictCompact _ (harrisUnitaryConstituent_compact L hHi))
      (BGChase.restrictLie π _ (harrisUnitaryConstituent_lie hn hπ L hHc hHi)) := by
  refine ⟨?_, fun W' hWK hWπ => ?_⟩
  · by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    apply hH0
    rw [eq_bot_iff]
    intro x hx
    have h1 := hdense hx
    have hV0 : (harrisUnitaryConstituent L H).map L.smoothEmbedding = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨v, hv, rfl⟩
      have hv0 : v = 0 :=
        congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : harrisUnitaryConstituent L H) 0)
      rw [hv0, map_zero]
      exact Submodule.zero_mem _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hV0, Submodule.bot_coe,
      closure_singleton, Set.mem_singleton_iff] at h1
    rw [h1]
    exact Submodule.zero_mem _
  let M : Submodule ℂ S∞ := W'.map (harrisUnitaryConstituent L H).subtype
  have hMV : M ≤ harrisUnitaryConstituent L H := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hMK : ∀ k : harrisUnitaryCompact n I d, ∀ m ∈ M, R∞ k m ∈ M := by
    rintro k _ ⟨w, hw, rfl⟩
    exact ⟨_, hWK k w hw, rfl⟩
  have hMπ : ∀ X : 𝔤¹, ∀ m ∈ M, π X m ∈ M := by
    rintro X _ ⟨w, hw, rfl⟩
    exact ⟨_, hWπ X w hw, rfl⟩
  have : CompleteSpace (M.map L.smoothEmbedding).topologicalClosure :=
    (M.map L.smoothEmbedding).isClosed_topologicalClosure.completeSpace_coe
  have hWH : (M.map L.smoothEmbedding).topologicalClosure ≤ H :=
    Submodule.topologicalClosure_minimal _ (fun _ ⟨m, hm, hmx⟩ => hmx ▸ (hMV hm).1) hHc
  rcases hHirr _ hWH (M.map L.smoothEmbedding).isClosed_topologicalClosure
      (fun g f hf => rightAction_mem_closure hn hπ L hHc hHi hH0 hHirr hdense hMV hMK hMπ g hf)
    with h | h
  · left
    rw [eq_bot_iff]
    intro w hw
    have h1 : L.smoothEmbedding (w : S∞) ∈ (M.map L.smoothEmbedding).topologicalClosure :=
      Submodule.le_topologicalClosure _ ⟨w, ⟨w, hw, rfl⟩, rfl⟩
    rw [h, Submodule.mem_bot, ← map_zero L.smoothEmbedding] at h1
    rw [Submodule.mem_bot]
    exact Subtype.ext (L.smoothEmbedding_injective h1)
  · right
    rw [eq_top_iff]
    intro v _
    have h1 := starProjection_closure_map_mem hn hπ L hHc hHi hH0 hHirr hMV hMK v.2
    have h2 : L.smoothEmbedding (v : S∞) ∈ (M.map L.smoothEmbedding).topologicalClosure := by
      rw [h]
      exact v.2.1
    rw [Submodule.starProjection_eq_self_iff.mpr h2] at h1
    obtain ⟨_, ⟨w, hw, rfl⟩, hwv⟩ := h1
    have hwv' : w = v := Subtype.ext (L.smoothEmbedding_injective hwv)
    exact hwv' ▸ hw

variable (n I d) in
/-- **Harish-Chandra's theorem from density.** The density statement
`HarrisUnitaryConstituentDenseStatement` implies `HarrisUnitaryHarishChandraStatement`: the
constituent of a nonzero topologically irreducible closed invariant subspace is an irreducible
admissible `(𝔤, K)`-module. -/
theorem harrisUnitaryHarishChandra_of_dense
    (hdense : HarrisUnitaryConstituentDenseStatement n I d) :
    HarrisUnitaryHarishChandraStatement n I d := by
  intro hn Δ _ _ π hπ L H hHc hHi hH0 hHirr
  exact ⟨isIrreducibleGKModule_harrisUnitaryConstituent_of_dense (Nat.zero_lt_of_lt hn) hπ L
      hHc hHi hH0 hHirr (hdense hn Δ ‹_› ‹_› L H hHc hHi),
    isAdmissibleGKModule_harrisUnitaryConstituent (Nat.zero_lt_of_lt hn) hπ L hHc hHi hH0 hHirr⟩

end Langlands.Shimura
