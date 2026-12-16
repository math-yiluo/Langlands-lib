import Langlands.Representation.RealReductive.WeylDiscriminantWeightIntegrableStatement
import Langlands.Representation.RealReductive.CartanScaledChartsProof
import Langlands.Representation.RealReductive.PolynomialChartFamilyProof
import Langlands.Representation.RealReductive.WeylDiscriminantComplexChartsProof
import Langlands.Representation.RealReductive.WeylDiscriminantChartReductionProof
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof
import Langlands.Representation.RealReductive.CartanFrameCompact
import Langlands.Representation.RealReductive.CartanThetaConjugacy
import Langlands.Representation.RealReductive.RegularCartanIncidence
import Langlands.Representation.RealReductive.CartanSubgroupNormalizer
import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

namespace RealReductiveGroup
open private conjSubalgebra_mul from Langlands.Representation.RealReductive.CartanFrameCompact
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Finitely many theta-stable Cartans suffice to cover regular conjugacy classes
when the norm-one group is the whole group. -/
private theorem regular_cartan_cover (h : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) :
    ∃ (r : ℕ) (t : Fin r → LieSubalgebra ℝ R.lieAlgebra),
      (∀ i, R.IsThetaStableCartan (t i)) ∧
      ∀ g : G, R.IsRegular g → ∃ (i : Fin r) (y : R.cartanSubgroup (t i)) (x : G),
        R.IsRegular ((y : R.zeroGroup) : G) ∧ g = x * ((y : R.zeroGroup) : G) * x⁻¹ := by
  classical
  obtain ⟨U, hU, hrep⟩ := R.exists_finset_cartanSubalgebra_conj h
  choose k hk using fun i : ↥U => R.exists_thetaStableCartan_conj h (hU i i.property)
  let b (i : ↥U) := R.conjSubalgebra (k i : G) i
  let e := Fintype.equivFin ↥U
  refine ⟨_, fun i => b (e.symm i), fun i => hk _, ?_⟩
  intro g hg
  let γ : R.zeroGroup := ⟨g, by rw [h₀]; exact Subgroup.mem_top _⟩
  let a := R.fixedSubalgebra g
  obtain ⟨i, hi, y, hy⟩ := hrep a (R.isCartanSubalgebra_fixedSubalgebra_of_innerType h hg)
  let j : ↥U := ⟨i, hi⟩
  let z := k j * y
  have hm : (R.cartanSubgroup a).map (MulAut.conj z).toMonoidHom = R.cartanSubgroup (b j) := by
    rw [← R.cartanSubgroup_conjSubalgebra]
    change R.cartanSubgroup (R.conjSubalgebra ((k j : G) * (y : G)) a) = _
    rw [conjSubalgebra_mul, hy]
  have hz : MulAut.conj z γ ∈ R.cartanSubgroup (b j) := by
    rw [← hm]
    exact ⟨γ, R.mem_cartanSubgroup_fixedSubalgebra γ, rfl⟩
  refine ⟨e j, ?_⟩
  dsimp only
  rw [e.symm_apply_apply]
  refine ⟨⟨_, hz⟩, (z : G)⁻¹, (R.isRegular_conjugate_iff z g).mpr hg, ?_⟩
  change g = (z : G)⁻¹ * ((z : G) * g * (z : G)⁻¹) * ((z : G)⁻¹)⁻¹
  group

end RealReductiveGroup

set_option maxHeartbeats 1800000 in
private theorem complexCharts_of_innerType (h : R.IsInnerType) (d : R.IwasawaCoordinates) :
    R.HasWeylDiscriminantComplexCharts h d := by
  classical
  let S := R.zeroReductive h
  obtain ⟨k, t, ht, hcover⟩ := RealReductiveGroup.regular_cartan_cover S
    (R.zeroReductive_isInnerType h) (R.zeroGroup_zeroReductive h)
  let m := Module.finrank ℝ S.lieAlgebra
  let a := Module.finBasis ℝ S.lieAlgebra
  choose r Z D b C hC H using fun i : Fin k => cartanScaledCharts R h d m a (t i) (ht i)
  obtain ⟨B, hB⟩ := (Set.finite_range D).bddAbove
  obtain ⟨l, hl⟩ := (Set.finite_range b).bddAbove
  obtain ⟨c, hc⟩ := (Set.finite_range C).bddAbove
  let ι := Σ i : Fin k, Fin (r i)
  let e := Fintype.equivFin ι
  obtain ⟨E, F, _, _, _, _, _, _, p, π, U, q, hp, hreal⟩ :=
    polynomialChartFamily A m ι fun i => Z i.1 i.2
  let ρ := fun x : R.zeroGroup => (S.toUnits x).val
  have hρ : Function.Injective ρ := fun _ _ he => S.toUnits_injective (Units.ext he)
  refine ⟨E, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, p, Function.invFun ρ ∘ π, hp, m, Fintype.card ι, B, a, U ∘ e.symm,
    q ∘ e.symm, max c 1, (l : ℝ), lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    Nat.cast_nonneg _, ?_⟩
  intro n g hg hn
  obtain ⟨i, y, x, hy, hx⟩ := hcover g ((R.isRegular_zeroReductive_iff h g).mpr hg)
  obtain ⟨j, z, J, s, hZ, hs, hlog, hz, hj⟩ := H i n g hn y x hy hx
  let w : ι := ⟨i, j⟩
  obtain ⟨u, hu, huπ, hut, hq, hJ⟩ := hreal w _ _ _ hZ
  refine ⟨e w, u, s, hu, ?_⟩
  simp only [Function.comp_apply, e.symm_apply_apply]
  refine ⟨?_, hut, hs, ?_, ?_, ?_⟩
  · filter_upwards [huπ] with v hv
    exact ⟨(congrArg (Function.invFun ρ) hv.1).trans (Function.leftInverse_invFun hρ _), hv.2⟩
  · intro j
    exact (hlog j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hB (Set.mem_range_self i))) (by positivity))
  · rw [hq]
    exact hz
  · dsimp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [hJ, Real.rpow_natCast]
    have hci : C i ≤ max c 1 := (hc (Set.mem_range_self i)).trans (le_max_left _ _)
    have hli : b i ≤ l := hl (Set.mem_range_self i)
    have hpos := hC i
    refine hj.trans_le ?_
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- The extended reciprocal Weyl denominator is integrable against a sufficiently
rapidly decreasing Harish-Chandra weight on the norm-one group. -/
theorem weylDiscriminantWeightIntegrable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    WeylDiscriminantWeightIntegrableStatement R := by
  apply weylDiscriminantChartReduction R
  intro h d
  exact weylDiscriminantComplexCharts R h d (complexCharts_of_innerType R h d)

end Langlands.RealReductive
