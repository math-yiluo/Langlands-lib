import Langlands.Covering.KazhdanPatterson.KPFiniteInvariantFactorizationStatement
import Langlands.Global.AdelicTestFunctionCompactAverage
import Langlands.Global.AdelicTestConvolution

noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open scoped CompactlySupported CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints

namespace FiniteFactorization
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "B" => FiniteAdelicGroupPoints F G

private theorem starInv_test {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    {f : A → ℂ} (hf : IsAdelicTestFunction F G f) :
    IsAdelicTestFunction F G (fun x => star (f x⁻¹)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  obtain ⟨⟨hc, hp, L, hLo, hL⟩, hcs, U, hUo, hU⟩ := isAdelicTestFunction_comp_inv hs hf
  refine ⟨⟨hc.star, ?_, L, hLo, fun l hl x => congrArg star (hL l hl x)⟩,
    hcs.comp_left (star_zero ℂ), U, hUo, fun l hl x => congrArg star (hU l hl x)⟩
  intro b
  apply (isPlotSmooth_iff_contMDiff F G hs _).2
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff (n := ∞)).contMDiff.comp
    ((isPlotSmooth_iff_contMDiff F G hs _).1 (hp b))

private theorem scale_test (z : ℂ) {f : A → ℂ} (hf : IsAdelicTestFunction F G f) :
    IsAdelicTestFunction F G (fun x => z * f x) := by
  obtain ⟨⟨hc, hp, L, hLo, hL⟩, hcs, U, hUo, hU⟩ := hf
  exact ⟨⟨continuous_const.mul hc, fun b => (InfinitePlotSmoothFunctions F G).smul_mem z (hp b),
    L, hLo, fun l hl x => congrArg (z * ·) (hL l hl x)⟩, hcs.comp_left (mul_zero z),
    U, hUo, fun l hl x => congrArg (z * ·) (hU l hl x)⟩

private def stabilizer (f : A → ℂ) : Subgroup B where
  carrier := {k | ∀ x, f (ofFinite F G k * x) = f x}
  one_mem' := by intro x; rw [map_one, one_mul]
  mul_mem' := by
    intro k l hk hl x
    rw [map_mul, mul_assoc, hk, hl]
  inv_mem' := by
    intro k hk x
    rw [map_inv]
    simpa only [mul_inv_cancel_left] using (hk ((ofFinite F G k)⁻¹ * x)).symm

private theorem stabilizer_compact {f : A → ℂ} (hf : IsAdelicTestFunction F G f)
    {x : A} (hx : f x ≠ 0) : IsCompact (stabilizer f : Set B) := by
  have hclosed : IsClosed (stabilizer f : Set B) := by
    change IsClosed {k : B | ∀ y, f (ofFinite F G k * y) = f y}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq
      (hf.1.1.comp ((ofFinite F G).continuous.mul continuous_const)) continuous_const
  refine (hf.2.1.image ((finite F G).continuous.comp
    (continuous_id.mul (continuous_const (y := x⁻¹))))).of_isClosed_subset hclosed ?_
  intro k hk
  refine ⟨ofFinite F G k * x, subset_tsupport f ?_, ?_⟩
  · exact Function.mem_support.mpr ((hk x).symm ▸ hx)
  · change finite F G (ofFinite F G k * x * x⁻¹) = k
    rw [mul_inv_cancel_right, finite_ofFinite]

/-- A single finite list of translations averages a finite family over a compact
subgroup. The cosets are left cosets and the translations use inverse representatives. -/
private theorem finite_average (K : Subgroup B) (hK : IsCompact (K : Set B))
    {n : ℕ} (φ : Fin n → C_c(A, ℂ)) (hφ : ∀ i, IsAdelicTestFunction F G (φ i)) :
    ∃ (m : ℕ) (_ : 0 < m) (t : Fin m → K), ∀ k : K, ∀ i x,
      ∑ j, φ i (ofFinite F G (t j) * (ofFinite F G k * x)) =
      ∑ j, φ i (ofFinite F G (t j) * x) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  choose L hLo hL using fun i => (hφ i).2.2
  let N : Subgroup K := (⨅ i, L i).subgroupOf K
  have hN : IsOpen (N : Set K) := by
    apply Subgroup.subgroupOf_isOpen
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hLo
  let : Finite (K ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  let : Fintype (K ⧸ N) := Fintype.ofFinite _
  let e := Fintype.equivFin (K ⧸ N)
  let r : K ⧸ N → K := Quotient.out
  have hr (c : K ⧸ N) : (r c : K ⧸ N) = c := Quotient.out_eq c
  refine ⟨_, Fintype.card_pos, fun j => (r (e.symm j))⁻¹, ?_⟩
  intro k i x
  let p : Equiv.Perm (K ⧸ N) := MulAction.toPerm k⁻¹
  let a : K ⧸ N → ℂ := fun c => φ i (ofFinite F G ((r c)⁻¹ : K) * x)
  have heq (c : K ⧸ N) : φ i (ofFinite F G ((r c)⁻¹ : K) * (ofFinite F G k * x)) = a (p c) := by
    have hc : (↑(k⁻¹ * r c) : K ⧸ N) = ↑(r (p c)) := by
      change p (↑(r c)) = _
      rw [hr, hr]
    have hm := QuotientGroup.eq.mp hc
    rw [mul_inv_rev, inv_inv] at hm
    have hi : (↑((r c)⁻¹ * k * r (p c)) : B) ∈ L i := Subgroup.mem_iInf.mp hm i
    have h := hL i _ hi (ofFinite F G ((r (p c))⁻¹ : K) * x)
    simpa only [a, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_assoc,
      mul_inv_cancel_left] using h
  simp only [heq]
  exact (e.symm.sum_comp (a ∘ p)).trans ((Equiv.sum_comp p a).trans (e.symm.sum_comp a).symm)

variable [LocallyOfFiniteType G.X.hom]
local notation "dg" => (Measure.haar : Measure A)

private theorem average_pairing {n m : ℕ} (hm : 0 < m) (t : Fin m → A)
    (φ ψ : Fin n → C_c(A, ℂ)) {b : ℂ} {g : A}
    (hb : ∀ j, b = ∑ i, ∫ a, φ i a * ψ i (a⁻¹ * (t j * g)) ∂dg) :
    b = ∑ i, ∫ a, ((m : ℂ)⁻¹ * ∑ j, φ i (t j * a)) * ψ i (a⁻¹ * g) ∂dg := by
  classical
  have hs (i : Fin n) (j : Fin m) : Integrable (fun a => φ i (t j * a) * ψ i (a⁻¹ * g)) dg := by
    have hc : Continuous (fun a => φ i (t j * a) * ψ i (a⁻¹ * g)) :=
      ((φ i).continuous.comp (continuous_const.mul continuous_id)).mul
        ((ψ i).continuous.comp (continuous_inv.mul continuous_const))
    exact hc.integrable_of_hasCompactSupport
      (((φ i).hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (t j))).mul_right
        (f' := fun a => ψ i (a⁻¹ * g)))
  have he (j : Fin m) : ∑ i, ∫ a, φ i (t j * a) * ψ i (a⁻¹ * g) ∂dg = b := by
    rw [hb j]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using
      (integral_mul_left_eq_self («μ» := dg) (fun a => φ i a * ψ i (a⁻¹ * (t j * g))) (t j))
  have hsum (i : Fin n) := integral_finsetSum Finset.univ (fun j _ => hs i j)
  simp only [mul_assoc, Finset.sum_mul, integral_const_mul, hsum]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne') b).symm

end FiniteFactorization

open FiniteFactorization

/-- Factorization with all finite adelic left symmetries preserved in the first tests. -/
theorem kpFiniteInvariantFactorization : KPFiniteInvariantFactorizationStatement := by
  classical
  intro F _ _ G _ _ hG f hf
  by_cases hz : ∀ x, f x = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i, by simp [hz]⟩
  obtain ⟨x, hx⟩ := not_forall.mp hz
  obtain ⟨n, φ, ψ, hφψ, he⟩ := IsAdelicTestFunction.exists_eq_sum_convolution hG hf
  obtain ⟨m, hm, r, hr⟩ := finite_average (stabilizer f) (stabilizer_compact hf hx)
    φ (fun i => (hφψ i).1)
  let t : Fin m → AdelicGroupPoints F G := fun j => ofFinite F G (r j)
  let u := fun i a => (m : ℂ)⁻¹ * ∑ j, φ i (t j * a)
  let v := fun i (a : AdelicGroupPoints F G) => star (ψ i a⁻¹)
  have hu (i) : IsAdelicTestFunction F G (u i) := by
    apply scale_test
    refine isAdelicTestFunction_finset_sum Finset.univ (fun j a => φ i (t j * a)) ?_
    intro j _
    simpa only [mul_one] using isAdelicTestFunction_comp_mul_mul hG.smoothDimension_spec
      (hφψ i).1 (t j) 1
  have hv (i) : IsAdelicTestFunction F G (v i) := starInv_test hG.smoothDimension_spec (hφψ i).2
  refine ⟨n, fun i => ⟨⟨u i, (hu i).1.1⟩, (hu i).2.1⟩, fun i => ⟨⟨v i, (hv i).1.1⟩, (hv i).2.1⟩,
    fun i => ⟨hu i, hv i⟩, ?_, ?_⟩
  · intro k hk i y
    exact congrArg ((m : ℂ)⁻¹ * ·) (hr ⟨k, hk⟩ i y)
  · intro g
    have hb (j : Fin m) : f g = ∑ i, ∫ a, φ i a * ψ i (a⁻¹ * (t j * g))
        ∂(Measure.haar : Measure (AdelicGroupPoints F G)) := ((r j).property g).symm.trans (he _)
    change f g = ∑ i, ∫ a, u i a * star (v i (g⁻¹ * a))
      ∂(Measure.haar : Measure (AdelicGroupPoints F G))
    simp only [v, mul_inv_rev, inv_inv, star_star]
    exact average_pairing hm t φ ψ hb

end Langlands.KazhdanPatterson
