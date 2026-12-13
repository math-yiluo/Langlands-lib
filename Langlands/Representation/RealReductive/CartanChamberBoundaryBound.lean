import Langlands.Representation.RealReductive.CartanChamberAnalyticSpace
import Langlands.Representation.RealReductive.CartanExponentialTubeBound
import Langlands.Representation.Archimedean.HarishChandraRegularGermEquations

/-! # Local bounds up to the boundary of Cartan chambers -/

noncomputable section

set_option autoImplicit false

open Filter Set Metric Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold
  Langlands.RealReductive Langlands.Analysis
open scoped Classical Topology ContDiff Manifold TensorProduct

namespace Langlands.Archimedean

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Extension along all segments based at any given regular point by a single
continuous function in the displacement variable. -/
def HasCartanSegmentExtension (W : Set F) (f : F → ℂ) : Prop :=
  ∀ y ∈ W, ∃ g : F → ℂ, Continuous g ∧ ∀ z : F,
    (∀ t ∈ Icc (0 : ℝ) 1, y + t • z ∈ W) → f (y + z) = g z

/-- The excluded exponential values cut a small closed ball into finitely many
convex patches, each admitting a continuous extension to its closure. -/
theorem HasCartanSegmentExtension.exists_bound {ι : Type*} [Fintype ι]
    {W : Set F} {f : F → ℂ} (hf : HasCartanSegmentExtension W f)
    (α : ι → F →ₗ[ℝ] ℂ) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    (hW : ∀ x, x ∈ W ↔ ∀ i, Complex.exp (α i x) ≠ a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 (0 : F), x ∈ W → ‖f x‖ ≤ C := by
  obtain ⟨r, hr, he⟩ := exists_radius_cartan_exp_eq_iff α
  let K := closedBall (0 : F) r
  have hw (x : F) (hx : x ∈ K) : x ∈ W ↔ ∀ i, α i x ≠ Complex.log (a i) := by
    rw [hW]
    apply forall_congr' fun i => not_congr ?_
    simpa using he x hx 0 i (by simp) _ (ha i)
  let S (s : ι → Bool × Bool) := K ∩ ⋂ i, (α i) ⁻¹' cartanWallHalfPlane (Complex.log (a i)) (s i)
  have hs (s) : S s ⊆ W := fun x hx => (hw x hx.1).mpr fun i =>
    (exists_mem_cartanWallHalfPlane_iff _ _).mp ⟨s i, mem_iInter.mp hx.2 i⟩
  have hb (s : ι → Bool × Bool) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S s, ‖f x‖ ≤ C := by
    have hc : Convex ℝ (S s) := (convex_closedBall _ _).inter
      (convex_iInter fun i => (convex_cartanWallHalfPlane _ _).linear_preimage _)
    by_cases hn : (S s).Nonempty
    · obtain ⟨y, hy⟩ := hn
      obtain ⟨g, hg, hfg⟩ := hf y (hs s hy)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : F) r).exists_bound_of_continuousOn
        (hg.comp (continuous_id.sub continuous_const) : Continuous (fun x => g (x - y))).continuousOn
      refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
      have heq : f x = g (x - y) := by
        simpa using hfg (x - y) (fun t ht => hs s (by
          rw [show y + t • (x - y) = (1 - t) • y + t • x by module]
          exact hc hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)))
      rw [heq]
      exact (hM x hx.1).trans (le_max_left _ _)
    exact ⟨0, le_rfl, fun x hx => (hn ⟨x, hx⟩).elim⟩
  choose C hC hbound using hb
  refine ⟨∑ s, C s, Finset.sum_nonneg fun s _ => hC s, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : F) hr] with x hx hreg
  choose s hs' using fun i => (exists_mem_cartanWallHalfPlane_iff _ _).mpr ((hw x hx).mp hreg i)
  exact (hbound s x ⟨hx, mem_iInter.mpr hs'⟩).trans
    (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ s))

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤ℂ)
local notation "Fℂ" => ℂ ⊗[ℝ] F

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {H : LieSubalgebra ℂ (ComplexGroupLieAlgebra (𝓘(ℝ, E)) G)}
  {X : H} (B : SortedWeightBasis H X)

omit [FiniteDimensional ℝ F] [T2Space G] in
private theorem cartanSliceTwist_add (e : Fℂ ≃ₗ[ℂ] H) (a : Fin B.n → ℂ) (x y : F) :
    cartanSliceTwist B e a (x + y) = cartanSliceTwist B e (cartanSliceTwist B e a x) y := by
  funext i
  simp only [cartanSliceTwist, TensorProduct.tmul_add, map_add, Complex.exp_add, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- The negative root factors times a regular eigenfunction stay bounded near
the translate, which may itself be singular. -/
theorem exists_bound_cartanChamberProduct
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (C : WeightBasis H)
    (χ : F → G) (hχ : ContMDiff J I ∞ χ) (h₀ : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (e : Fℂ ≃ₗ[ℂ] H)
    (he : ∀ v, ((sliceTangent χ).toLinearMap.baseChange ℂ) v = (e v : 𝔤ℂ))
    (b : G) (a : Fin B.n → ℂ) (ha : ∀ i, a i ≠ 0)
    (hAdH : ∀ x, ∀ h : H, complexGroupAdjoint I (b * χ x) (h : 𝔤ℂ) = h)
    (hAd : ∀ x, ∀ i, complexGroupAdjoint I (b * χ x) (B.b i) =
      cartanSliceTwist B e a x i • B.b i)
    (hreg : ∀ x, IsHarishChandraRegular I (b * χ x) ↔
      ∀ i, cartanSliceTwist B e a x i = 1 → realWeight B.w X i = 0)
    {ξ : Z → ℂ} {Θ : G → ℂ} (hΘ : HasRegularEigenfunctionGerms Θ ξ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 (0 : F), IsHarishChandraRegular I (b * χ x) →
      ‖(∏ i : B.NegativeLetterIndex, (1 - cartanSliceTwist B e a x i)) * Θ (b * χ x)‖ ≤ M := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : Finite (rootReflectionGroup H) := hC.finite_rootReflectionGroup
  let : Fintype (rootReflectionGroup H) := Fintype.ofFinite _
  obtain ⟨S, _, hana, hsol⟩ := exists_analyticSpace_of_cartanRadialEquations B hC hX (C.rho X)
    χ hχ h₀ hadd e he (cartanSliceWeylAction e)
    (exists_cartanRadialSymbol_of_weylInvariant hC hX B C e) ξ
  let W := {x : F | IsHarishChandraRegular I (b * χ x)}
  let P (x : F) := (∏ i : B.NegativeLetterIndex, (1 - cartanSliceTwist B e a x i)) * Θ (b * χ x)
  have hext : HasCartanSegmentExtension W P := by
    intro y _
    let V := {z : F | y + z ∈ W}
    have hV : IsOpen V := (isOpen_setOf_isHarishChandraRegular I).preimage
      (continuous_const.mul (hχ.continuous.comp (continuous_const.add continuous_id)))
    have hshift (z : F) : b * χ y * χ z = b * χ (y + z) := by rw [hadd, mul_assoc]
    obtain ⟨f, hf, heval⟩ := hsol (b * χ y) (cartanSliceTwist B e a y) hV
      (fun z hz => by rw [← cartanSliceTwist_add]; exact (hreg _).mp hz)
      (fun z _ => by rw [hshift]; exact hAdH _)
      (fun z _ => by rw [hshift, ← cartanSliceTwist_add]; exact hAd _)
      Θ (fun z hz => hΘ _ (by rw [hshift]; exact hz))
    let L := (((C.rho X).comp e.toLinearMap).restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ F 1)
    refine ⟨fun z => f z / Complex.exp (L z), (continuousOn_univ.mp (hana f hf).continuousOn).div
      L.continuous_of_finiteDimensional.cexp (fun _ => Complex.exp_ne_zero _), fun z hz => ?_⟩
    change P (y + z) = f z / Complex.exp (L z)
    rw [heval z hz, hshift, cartanChamberDenominator, ← cartanSliceTwist_add]
    rw [mul_assoc]
    exact (mul_div_cancel_left₀ (P (y + z)) (Complex.exp_ne_zero (L z))).symm
  let ι := {i : Fin B.n // realWeight B.w X i ≠ 0}
  let α (i : ι) := (((weightForm (weightSpace_ne_bot_of_mem (B.mem i.val) (B.b.ne_zero i.val))).comp
    e.toLinearMap).restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ F 1)
  apply hext.exists_bound α (fun i => (a i.val)⁻¹) (fun i => inv_ne_zero (ha _))
  intro x
  change IsHarishChandraRegular I (b * χ x) ↔ _
  rw [hreg]
  have heq (i : ι) : Complex.exp (α i x) = (a i.val)⁻¹ ↔ cartanSliceTwist B e a x i.val = 1 :=
    by
      change _ ↔ a i.val * Complex.exp (α i x) = 1
      rw [mul_comm, mul_eq_one_iff_eq_inv₀ (ha i.val)]
  exact ⟨fun h i h' => i.property (h _ ((heq i).mp h')), fun h i hi => by
    by_contra hn
    exact h ⟨i, hn⟩ ((heq _).mpr hi)⟩

end Langlands.Archimedean
