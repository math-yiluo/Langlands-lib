import Langlands.Global.HermitianColumnLattice

/-! # Finite Gram bounds for independent adelic columns -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura NumberField Topology
open scoped TensorProduct ENNReal

namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A)
local notation "Xf" => (Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩

variable (q : B × B → B × B → B)
    (p : (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) → (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) → (ℝ ⊗[ℚ] B))
    (w : (Af ⊗[ℚ] B × Af ⊗[ℚ] B) → (Af ⊗[ℚ] B × Af ⊗[ℚ] B) → (Af ⊗[ℚ] B))

/-- The pairings of transformed rational columns are the extensions of their
rational pairings at the two components. -/
def RealizesColumnGram (g : X ≃ₗ[ℝ] X) (k : Xf ≃ₜ+ Xf) : Prop :=
  ∀ x y : B × B,
    p (g (columnAtReal x)) (g (columnAtReal y)) = (1 : ℝ) ⊗ₜ[ℚ] q x y ∧
    w (k (columnAtFinite x)) (k (columnAtFinite y)) = (1 : Af) ⊗ₜ[ℚ] q x y

/-- Rational values lying in the two images of pairs of bounded columns. -/
def boundedGramValues (U : Set X) (K : Set Xf) : Set B :=
  {a | (1 : ℝ) ⊗ₜ[ℚ] a ∈ (fun z => p z.1 z.2) '' (U ×ˢ U) ∧
       (1 : Af) ⊗ₜ[ℚ] a ∈ (fun z => w z.1 z.2) '' (K ×ˢ K)}

variable (hp : Continuous (fun z : (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) × (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) => p z.1 z.2))
    (hw : Continuous (fun z : (Af ⊗[ℚ] B × Af ⊗[ℚ] B) × (Af ⊗[ℚ] B × Af ⊗[ℚ] B) => w z.1 z.2))
    (hscl : ∀ (r s : ℝ) (x y : (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B)), p (r • x) (s • y) = (r*s) • p x y)

include hp hw in
theorem finite_boundedGramValues {U : Set X} {K : Set Xf}
    (hU : IsCompact U) (hK : IsCompact K) : (boundedGramValues p w U K).Finite :=
  finite_rational_levels ((hU.prod hU).image hp) ((hK.prod hK).image hw)

include hscl in
omit [Module.Finite ℚ B] in
private theorem mem_boundedGramValues {U : Set X} {K : Set Xf}
    {g : X ≃ₗ[ℝ] X} {k : Xf ≃ₜ+ Xf} (h : RealizesColumnGram q p w g k) {x y : B × B}
    (hx : k (columnAtFinite x) ∈ K) (hy : k (columnAtFinite y) ∈ K)
    {r : ℝ} (hr : r ≠ 0) (hu : r • g (columnAtReal x) ∈ U)
    (hv : r⁻¹ • g (columnAtReal y) ∈ U) : q x y ∈ boundedGramValues p w U K := by
  refine ⟨⟨(_, _), ⟨hu,hv⟩, ?_⟩, ⟨(_, _), ⟨hx,hy⟩, (h x y).2⟩⟩
  dsimp only
  rw [hscl, mul_inv_cancel₀ hr, one_smul, (h x y).1]

include hp hscl in
private theorem bounded_gram_scale {U : Set X} {S : Set B}
    (hU : IsCompact U) (hS : S.Finite) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (g : X ≃ₗ[ℝ] X) (k : Xf ≃ₜ+ Xf), RealizesColumnGram q p w g k →
      ∀ s : ℝ, 1 ≤ s → ∀ x : B × B, s • g (columnAtReal x) ∈ U →
        q x x ∈ S → q x x ≠ 0 → s ≤ D := by
  let F : X × X → A := fun z => p z.1 z.2
  let T := (fun a : B => ‖(1 : ℝ) ⊗ₜ[ℚ] a‖) '' S
  have hT : T.Finite := hS.image _
  have hc : IsCompact (⋃ d ∈ T, (fun a : A => ‖a‖ / d) '' (F '' (U ×ˢ U))) :=
    hT.isCompact_biUnion (fun d _ => ((hU.prod hU).image hp).image (continuous_norm.div_const d))
  obtain ⟨D,hD⟩ := hc.bddAbove
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro g k h s hs x hx ha hne
  have he : ‖(1 : ℝ) ⊗ₜ[ℚ] q x x‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    exact (map_ne_zero_iff (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
      (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective)).mpr hne
  refine le_trans (show s ≤ s*s by nlinarith) (le_trans (hD ?_) (le_max_right _ _))
  refine mem_biUnion ⟨_,ha,rfl⟩ ⟨_, ⟨(_, _), ⟨hx,hx⟩,rfl⟩, ?_⟩
  dsimp only [F]
  rw [hscl, (h x x).1, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_self_nonneg _), mul_div_cancel_right₀ _ he]

variable {d : ℕ} (b : Basis (Fin d) ℚ (B × B))

/-- The scale can be chosen equal to one off the isotropic locus. The first
Gram row ranges over a finite set, as does the last entry off that locus. -/
def HasAdelicColumnGram : Prop :=
  ∃ (U : Set X) (K : Set Xf) (S : Set B), IsCompact U ∧ IsCompact K ∧ S.Finite ∧
    ∀ (g : X ≃ₗ[ℝ] X) (k : Xf ≃ₜ+ Xf), MeasurePreserving (Prod.map g k) (columnHaar b) (columnHaar b) →
      RealizesColumnGram q p w g k → ∃ (s : ℝ) (x y : B × B), 1 ≤ s ∧ IndependentColumns x y ∧
        k (columnAtFinite x) ∈ K ∧ k (columnAtFinite y) ∈ K ∧
        s • g (columnAtReal x) ∈ U ∧ s⁻¹ • g (columnAtReal y) ∈ U ∧
        q x x ∈ S ∧ q x y ∈ S ∧ (q x x ≠ 0 → s = 1 ∧ q y y ∈ S)

include hp hw hscl in
theorem hasAdelicColumnGram [IsSimpleRing B] (hdiv : ∀ a : B, a ≠ 0 → IsUnit a) :
    HasAdelicColumnGram q p w b := by
  obtain ⟨K,C,hK,hC,h⟩ := exists_adelic_short_columns b hdiv
  let U := Metric.closedBall (0 : X) C
  have hU : IsCompact U := isCompact_closedBall _ _
  have hS := finite_boundedGramValues p w hp hw hU hK
  obtain ⟨D,hD,hd⟩ := bounded_gram_scale q p w hp hscl hU hS
  let V := Metric.closedBall (0 : X) (D * C)
  have hV : IsCompact V := isCompact_closedBall _ _
  have hc : 0 ≤ C := by linarith
  have huv : U ⊆ V := Metric.closedBall_subset_closedBall (le_mul_of_one_le_left hc hD)
  refine ⟨V,K,_,hV,hK,hS.union (finite_boundedGramValues p w hp hw hV hK),?_⟩
  intro g k hm he
  obtain ⟨s,x,y,hs,hi,hx',hy',hu,hv⟩ := h g k hm
  have hs' : 0 < s := by linarith
  have hu' : s • g (columnAtReal x) ∈ U := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs']
    exact hu
  have hux : g (columnAtReal x) ∈ U := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg _) hs).trans hu
  have hv' : s⁻¹ • g (columnAtReal y) ∈ U := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs'),
      inv_mul_le_iff₀ hs']
    exact hv
  have ha := mem_boundedGramValues q p w hscl he hx' hx' one_ne_zero
    (show (1 : ℝ) • g (columnAtReal x) ∈ U by simpa) (by simpa)
  have hab := mem_boundedGramValues q p w hscl he hx' hy' hs'.ne' hu' hv'
  by_cases h₀ : q x x = 0
  · exact ⟨s,x,y,hs,hi,hx',hy',huv hu',huv hv',Or.inl ha,Or.inl hab,fun hne => (hne h₀).elim⟩
  have hd' := hd g k he s hs x hu' ha h₀
  have hvy : g (columnAtReal y) ∈ V := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv.trans (mul_le_mul_of_nonneg_right hd' hc)
  have hb := mem_boundedGramValues q p w hscl he hy' hy' one_ne_zero
    (show (1 : ℝ) • g (columnAtReal y) ∈ V by simpa) (by simpa)
  exact ⟨1,x,y,le_rfl,hi,hx',hy',by simpa using huv hux,by simpa using hvy,
    Or.inl ha,Or.inl hab,fun _ => ⟨rfl,Or.inr hb⟩⟩

end Langlands.Global.WeilSiegel
