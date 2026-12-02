import Langlands.AlgebraicGeometry.DvrAffineReducedFibre.FibreTests
import Langlands.AlgebraicGeometry.Picard.DiscreteValuationRingSelfProductLineBundleExtensionProof
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.CommutativeAlgebra.PrincipalLocalizationNormalization
import StacksFrontier.RingTheory.DiscreteValuationRing.EppCompletionInput
import StacksFrontier.RingTheory.Nagata.CompleteLocalRing
import StacksFrontier.RingTheory.Nagata.IntegralClosure
import StacksFrontier.RingTheory.Nagata.Universes

/-! # Normalization of a flat affine model with smooth generic fibre -/

noncomputable section

universe u

open IsLocalRing IsLocalization TensorProduct
open Langlands.CommutativeAlgebra

namespace Langlands.AlgebraicGeometry

private theorem finite_integralClosure_of_nagata {D T : Type u} [CommRing D] [CommRing T]
    [Algebra D T] [Algebra.EssFiniteType D T] [IsReduced T] (hD : StacksIsNagataRing D) :
    Module.Finite D (integralClosure D T) := by
  have : IsNoetherianRing D := hD.1
  exact IsIntegralClosure.finite_of_essFiniteType_of_isReduced
    (R := D) (S := T) (A := integralClosure D T) hD.2

private theorem compare_integralClosure_of_approximation {D E S T : Type u}
    [CommRing D] [CommRing E] [CommRing S] [CommRing T] [Algebra D E]
    [Algebra D S] [Algebra E T] [Algebra D T] [IsScalarTower D E T]
    [IsNoetherianRing D] [Module.FaithfullyFlat D E] (s : D)
    [Away s S] [Away (algebraMap D E s) T] [Module.Finite E (integralClosure E T)]
    (hs : s ∈ nonZeroDivisors D) (happrox : ∀ (n : ℕ) (b : E), ∃ (a : D) (d : E),
      b = algebraMap D E a + d * algebraMap D E s ^ n) :
    Module.Finite D (integralClosure D S) ∧ ∃ (g : S →ₐ[D] T),
      Function.Bijective (fun z : E ⊗[D] integralClosure D S =>
        integralClosureBaseChangeHom (B := E) g z) := by
  have : Away ((Algebra.ofId D E) s) T := ‹Away (algebraMap D E s) T›
  let g : S →ₐ[D] T := Away.mapₐ S T (Algebra.ofId D E) s
  exact ⟨finite_integralClosure_away_of_faithfullyFlat (B := E) hs g, g,
    bijective_integralClosureBaseChangeHom_away (B := E) hs g happrox⟩

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

local notation "O" => AdicCompletion (maximalIdeal R) R

private theorem exists_approx_adicCompletion {π : R} (hπ : Irreducible π) (n : ℕ) (z : O) :
    ∃ (a : R) (d : O), z = algebraMap R O a + d * algebraMap R O π ^ n := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (z.val n)
  have hm : z - algebraMap R O a ∈
      (maximalIdeal R) ^ n • (⊤ : Submodule R O) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal R).fg_of_isNoetherianRing,
      LinearMap.mem_ker, map_sub, sub_eq_zero, AdicCompletion.algebraMap_apply]
    simpa [AdicCompletion.eval] using ha.symm
  have hI : z - algebraMap R O a ∈ ((maximalIdeal R) ^ n).map (algebraMap R O) := by
    rwa [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map]
  have he := congrArg (fun I : Ideal R => (I ^ n).map (algebraMap R O))
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ)
  change ((maximalIdeal R) ^ n).map (algebraMap R O) = _ at he
  rw [he, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow] at hI
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hI
  exact ⟨a, d, by rw [hd]; abel⟩

variable (A : Type u) [CommRing A] [Algebra R A]

local notation "Â" => O ⊗[R] A
local notation "G" => A ⊗[R] FractionRing R
local notation "H" => Â ⊗[O] FractionRing O

local instance : Algebra A Â := Algebra.TensorProduct.rightAlgebra

private theorem away_completionGenericFibre {π : R} (hπ : Irreducible π) :
    Away (algebraMap A Â (algebraMap R A π)) H := by
  have := isLocalizationAway_fractionRing_of_dvr O (FractionRing O)
    (IsDiscreteValuationRing.irreducible_algebraMap_adicCompletion R hπ)
  rw [← IsScalarTower.algebraMap_apply R A Â, IsScalarTower.algebraMap_apply R O Â]
  exact Away.tensor ..

/-- The `A`-algebra map between the coordinate rings of the generic fibres
before and after changing the base DVR to its completion. -/
def genericFibreMapToDvrCompletion : G →ₐ[A] H := by
  let π := (IsDiscreteValuationRing.exists_irreducible R).choose
  have hπ : Irreducible π := (IsDiscreteValuationRing.exists_irreducible R).choose_spec
  have := isLocalizationAway_fractionRing_of_dvr R (FractionRing R) hπ
  have : Away (algebraMap R A π) G := Away.tensor ..
  have : Away ((Algebra.ofId A Â) (algebraMap R A π)) H := away_completionGenericFibre R A hπ
  exact Away.mapₐ G H (Algebra.ofId A Â) (algebraMap R A π)

private theorem exists_approx_tensor_adicCompletion {π : R} (hπ : Irreducible π)
    (n : ℕ) (z : Â) :
    ∃ (a : A) (d : Â), z = algebraMap A Â a + d * algebraMap A Â (algebraMap R A π) ^ n := by
  induction z with
  | tmul o a =>
    obtain ⟨r, d, hr⟩ := exists_approx_adicCompletion R hπ n o
    refine ⟨r • a, d ⊗ₜ[R] a, ?_⟩
    have he : algebraMap A Â (algebraMap R A π) = algebraMap O Â (algebraMap R O π) := by
      rw [← IsScalarTower.algebraMap_apply R A Â, ← IsScalarTower.algebraMap_apply R O Â]
    have hpow : algebraMap A Â (algebraMap R A π) ^ n = (algebraMap R O π ^ n) ⊗ₜ[R] 1 := by
      rw [he, ← map_pow]
      rfl
    rw [hr, add_tmul, hpow, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    congr 1
    rw [Algebra.TensorProduct.right_algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      smul_tmul]
  | add x y hx hy =>
    obtain ⟨a, d, hx⟩ := hx
    obtain ⟨a', d', hy⟩ := hy
    exact ⟨a + a', d + d', by rw [hx, hy, map_add, add_mul]; abel⟩

private theorem finite_integralClosure_genericFibre_over_completion [Algebra.FiniteType R A]
    [Algebra.Smooth (FractionRing R) (FractionRing R ⊗[R] A)] :
    Module.Finite Â (integralClosure Â H) := by
  have : Algebra.Smooth (FractionRing O) (FractionRing O ⊗[O] Â) :=
    DvrAffineReducedFibre.smooth_genericFibre_baseChange (A := A)
      (FaithfulSMul.algebraMap_injective R O)
  have : IsReduced (FractionRing O ⊗[O] Â) :=
    SmoothReducedProof.isReduced_of_smooth_of_domain (FractionRing O) (FractionRing O ⊗[O] Â)
  have : IsReduced H := isReduced_of_injective (Algebra.TensorProduct.comm O Â _).toRingHom
    (Algebra.TensorProduct.comm O Â _).injective
  have hN : StacksIsNagataRing Â := StacksIsNagataRing.of_finiteType
    (A := O) StacksIsNagataRing.of_isPrecomplete_maximalIdeal
  have : Algebra.EssFiniteType Â H :=
    Algebra.EssFiniteType.of_isLocalization H (Algebra.algebraMapSubmonoid Â (nonZeroDivisors O))
  exact finite_integralClosure_of_nagata (D := Â) (T := H) hN

/-- For a flat finite-type algebra with smooth generic fibre over a DVR, its
integral closure inside that fibre is finite. After base change to the completed
DVR, the natural map gives the integral closure inside the new generic fibre. -/
theorem finite_and_baseChange_integralClosure_genericFibre_dvr [Module.Flat R A]
    [Algebra.FiniteType R A]
    [Algebra.Smooth (FractionRing R) (FractionRing R ⊗[R] A)] :
    Module.Finite A (integralClosure A G) ∧
      ∃ (g : G →ₐ[A] H), Function.Bijective (fun z : Â ⊗[A] integralClosure A G =>
        integralClosureBaseChangeHom (A := A) (B := Â) (S := G) (T := H) g z) := by
  have : Module.FaithfullyFlat R O := AdicCompletion.faithfullyFlat_of_le_ringJacobson _
    (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson ⊥)
  have : Module.FaithfullyFlat A Â := Module.FaithfullyFlat.of_linearEquiv A (A ⊗[R] O)
    (Algebra.TensorProduct.commRight R A O).symm.toLinearEquiv
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := isLocalizationAway_fractionRing_of_dvr R (FractionRing R) hπ
  have : Away (algebraMap R A π) G := Away.tensor ..
  have : Away (algebraMap A Â (algebraMap R A π)) H := away_completionGenericFibre R A hπ
  have : Module.Finite Â (integralClosure Â H) :=
    finite_integralClosure_genericFibre_over_completion R A
  have hreg : algebraMap R A π ∈ nonZeroDivisors A := by
    refine mem_nonZeroDivisors_iff_left.mpr fun a ha => ?_
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A)
      (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
      (show π • a = π • (0 : A) by rw [Algebra.smul_def, ha, smul_zero])
  exact compare_integralClosure_of_approximation (D := A) (E := Â) (S := G) (T := H)
    (algebraMap R A π) hreg (exists_approx_tensor_adicCompletion R A hπ)

variable [Module.Flat R A] [Algebra.FiniteType R A]
  [Algebra.Smooth (FractionRing R) (FractionRing R ⊗[R] A)]

/-- The base change of the integral closure in the generic fibre to the
completed DVR, as the integral closure in the new generic fibre. -/
def integralClosureDvrCompletionEquiv :
    Â ⊗[A] integralClosure A G ≃ₐ[Â] integralClosure Â H := by
  apply AlgEquiv.ofBijective (integralClosureBaseChangeHom (A := A) (B := Â) (S := G) (T := H)
    (genericFibreMapToDvrCompletion R A))
  obtain ⟨g, hg⟩ := (finite_and_baseChange_integralClosure_genericFibre_dvr R A).2
  have : Subsingleton (G →ₐ[A] H) :=
    IsLocalization.algHom_subsingleton (S := G) (P := H)
      (Algebra.algebraMapSubmonoid A (nonZeroDivisors R))
  rwa [Subsingleton.elim g (genericFibreMapToDvrCompletion R A)] at hg

@[simp]
theorem integralClosureDvrCompletionEquiv_tmul (b : Â) (z : integralClosure A G) :
    (integralClosureDvrCompletionEquiv R A (b ⊗ₜ[A] z) : H) =
      b • genericFibreMapToDvrCompletion R A z := rfl

end Langlands.AlgebraicGeometry
