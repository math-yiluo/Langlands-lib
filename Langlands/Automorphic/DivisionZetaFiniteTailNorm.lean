import Langlands.Algebra.ReducedNormFiniteChart
import Langlands.Automorphic.DivisionZetaNormLocalization
import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.Representation.Unramified.MinusculeCosets
import Langlands.Automorphic.DivisionZeta.AdelicTwist

/-! # The norm-one locus of an integral finite adelic zeta test -/

noncomputable section

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct WithZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GodementJacquet.SimpleAlgebra

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "Ad" => AdelicGroupPoints F G
local notation "χ" => CentralSimpleUnits.reducedNormHom F A
local notation "P" => FinitePlace F
local notation "K" p:max => FiniteCompletion F p

/-- The norm of the reduced norm is continuous on the adelic group of units, for any central simple
algebra `A`. -/
theorem continuous_reducedNormAbs_of_simple : Continuous (reducedNormAbs F A) := by
  change Continuous (fun g => reducedNormAbs F A g)
  simp_rw [reducedNormAbs_eq_characterNorm]
  exact NNReal.continuous_coe.comp (Units.continuous_val.comp (characterNorm F G χ).continuous)

private theorem localCharacterNorm_eq (p : P) (x : PlaceGroupPoints F G (.inr p)) :
    ((localCharacterNorm F G χ (.inr p) x : ℝ≥0) : ℝ) = finiteReducedNormAbs F A p x := by
  rw [← reducedNormAbs_ofPlace, reducedNormAbs_eq_characterNorm, characterNorm_ofPlace]

/-- On the finite adelic group the norm is the finite-support product of its local norms. -/
theorem reducedNormAbs_ofFinite_eq_finprod (b : FiniteAdelicGroupPoints F G) :
    reducedNormAbs F A (ofFinite F G b) =
      ∏ᶠ p, finiteReducedNormAbs F A p (atPlace F G (.inr p) (ofFinite F G b)) := by
  have hinf (v : NumberField.InfinitePlace F) : atPlace F G (.inl v) (ofFinite F G b) = 1 := by
    change atInfinitePlace F G v (ofFinite F G b) = 1
    rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofFinite, map_one]
  rw [reducedNormAbs_eq_characterNorm, coe_characterNorm_eq_prod_localCharacterNorm]
  simp only [hinf, map_one, Units.val_one, NNReal.coe_one, Finset.prod_const_one, one_mul]
  simp_rw [localCharacterNorm_eq]

private theorem finiteLocalNorm_hasFiniteMulSupport (a : Ad) :
    Function.HasFiniteMulSupport (fun p => finiteReducedNormAbs F A p (atPlace F G (.inr p) a)) := by
  simp_rw [← localCharacterNorm_eq, coe_localCharacterNorm_atFinitePlace]
  exact NumberField.FiniteAdeleRing.hasFiniteMulSupport_norm
    (ideleProductEquiv F (character F G χ a)).2

/-- If each local norm is at most one, the finite adelic norm is at most one.
Equality holds exactly when every local norm is one. -/
theorem reducedNormAbs_ofFinite_le_one_iff_eq_one (b : FiniteAdelicGroupPoints F G)
    (h : ∀ p : P, finiteReducedNormAbs F A p (atPlace F G (.inr p) (ofFinite F G b)) ≤ 1) :
    reducedNormAbs F A (ofFinite F G b) ≤ 1 ∧
      (reducedNormAbs F A (ofFinite F G b) = 1 ↔
        ∀ p : P, finiteReducedNormAbs F A p (atPlace F G (.inr p) (ofFinite F G b)) = 1) := by
  classical
  let w (p : P) := finiteReducedNormAbs F A p (atPlace F G (.inr p) (ofFinite F G b))
  have hw (p : P) : 0 ≤ w p := norm_nonneg _
  have hf := finiteLocalNorm_hasFiniteMulSupport F A (ofFinite F G b)
  let S := hf.toFinset
  have he : reducedNormAbs F A (ofFinite F G b) = ∏ p ∈ S, w p := by
    rw [reducedNormAbs_ofFinite_eq_finprod,
      finprod_eq_prod_of_mulSupport_toFinset_subset w hf (Finset.Subset.rfl)]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact Finset.prod_le_one₀ (fun p _ => hw p) (fun p _ => h p)
  constructor
  · intro hn p
    by_contra hp
    have hpS : p ∈ S := hf.mem_toFinset.mpr hp
    have hlt : w p < 1 := lt_of_le_of_ne (h p) hp
    have hmul := Finset.prod_le_one₀ (s := S.erase p) (fun q _ => hw q) (fun q _ => h q)
    have h₀ : (∏ q ∈ S, w q) < 1 := by
      rw [← S.mul_prod_erase w hpS]
      exact (mul_le_of_le_one_right (hw p) hmul).trans_lt hlt
    exact h₀.ne (he.symm.trans hn)
  · intro hn
    rw [he]
    exact Finset.prod_eq_one fun p _ => hn p

/-- In a split chart the local norm is the normalized completion norm of the determinant. -/
theorem finiteReducedNormAbs_eq_chartDet (p : P) (r : ℕ)
    (t : K p ⊗[F] A ≃ₐ[K p] Matrix (Fin (r + 1)) (Fin (r + 1)) (K p))
    (x : PlaceGroupPoints F G (.inr p)) :
    finiteReducedNormAbs F A p x = ‖(FiniteAlgebraUnits.PlaceChart.matrixChart A p r t x).val.det‖ := by
  unfold finiteReducedNormAbs
  change ‖reducedNorm F A (K p) (FiniteAlgebraAdelicCoordinates.localUnits (Module.finBasis F A) p x).val‖ = _
  rw [reducedNorm_eq_chart_det_fintype F A t]
  rfl

/-- An integral matrix has local norm at most one, with equality precisely on the integral
unit subgroup. -/
theorem finiteReducedNormAbs_le_one_of_chartIntegral (p : P) (r : ℕ)
    (t : K p ⊗[F] A ≃ₐ[K p] Matrix (Fin (r + 1)) (Fin (r + 1)) (K p))
    (x : PlaceGroupPoints F G (.inr p))
    (hx : (FiniteAlgebraUnits.PlaceChart.matrixChart A p r t x).val ∈
      (p.adicCompletionIntegers F).matrix) :
    finiteReducedNormAbs F A p x ≤ 1 ∧
      (finiteReducedNormAbs F A p x = 1 ↔ x ∈ FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r t) := by
  let v : Valuation (K p) ℤᵐ⁰ := Valued.v
  let g := FiniteAlgebraUnits.PlaceChart.matrixChart A p r t x
  have hO : (p.adicCompletionIntegers F).toSubring = v.integer := by
    ext y
    change y ∈ p.adicCompletionIntegers F ↔ y ∈ v.integer
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.mem_integer_iff]
  have hm (i j : Fin (r + 1)) : g i j ∈ v.integer := by
    rw [← hO]
    exact hx i j
  have hd := Langlands.GeneralLinear.Cartan.det_mem_integer (v := v) g.val hm
  rw [finiteReducedNormAbs_eq_chartDet]
  refine ⟨(Valued.toNormedField.norm_le_one_iff (Γ₀ := ℤᵐ⁰)).mpr ((Valuation.mem_integer_iff v _).mp hd), ?_⟩
  rw [Valued.toNormedField.norm_eq_one_iff (Γ₀ := ℤᵐ⁰)]
  change v g.val.det = 1 ↔ g ∈ Langlands.GeneralLinearGroup.integralSubgroup _ _
  rw [hO, Langlands.GeneralLinearGroup.mem_integralSubgroup, ← Langlands.Conductor.mem_integralSubgroup]
  exact ⟨Langlands.Unramified.MinusculeCosets.mem_integralSubgroup_of_det (v := v) hm,
    Langlands.Unramified.MinusculeCosets.valuation_det_eq_one (v := v)⟩

/-- A regular determinant of normalized absolute value one gives local reduced norm of
absolute value one. -/
theorem finiteReducedNormAbs_eq_one_of_regularDet (p : P)
    (x : PlaceGroupPoints F G (.inr p))
    (hx : (CompletionPadic.topologicalData p).normalizedAbs
      (LinearMap.det (LinearMap.mulLeft (K p)
        (FiniteAlgebraAdelicCoordinates.localUnits (Module.finBasis F A) p x).val)) = 1) :
    finiteReducedNormAbs F A p x = 1 := by
  let : Algebra.IsCentral (K p) ((K p) ⊗[F] A) := isCentral_baseChange F A (K p)
  let : IsSimpleRing ((K p) ⊗[F] A) := isSimpleRing_baseChange F A (K p)
  rw [finiteReducedNormAbs_eq_normalizedAbs]
  have habs (y : K p) : (CompletionPadic.topologicalData p).normalizedAbs y = ‖y‖ := by
    rw [← RankinSelbergGlobal.DeterminantProducts.normalizedAbs_eq_completion_norm]
    rw [PadicField.TopologicalData.normalizedAbs_eq_canonicalNorm_pow_degree,
      PadicField.TopologicalData.normalizedAbs_eq_canonicalNorm_pow_degree]
  rw [det_mulLeft_eq_reducedNormOf_pow, habs, norm_pow] at hx
  rw [habs]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (reducedDegree_pos (K p) ((K p) ⊗[F] A)).ne').mp hx

end Langlands.Automorphic.DivisionZeta
