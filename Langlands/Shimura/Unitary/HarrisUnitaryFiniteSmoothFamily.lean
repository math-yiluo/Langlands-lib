import Langlands.Representation.Archimedean.GKModulePi
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential
import Langlands.Shimura.Unitary.HarrisUnitaryComplexQuotientDifferential
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientHaarPairing

/-! # Compact-finite smooth functions on a finite family of compact norm-one quotients

Let `Δ_i`, `i ∈ ι`, be a finite family of discrete subgroups of the norm-one group `G¹` with
compact quotients `Δ_i \ G¹`. The product of the smooth function spaces carries the
componentwise right translation by the compact group `K_c` and the componentwise complexified
differential. Its compact-finite vectors form the product of the compact-finite subspaces of
the factors, a `(𝔤, K)`-module. On this product the sum of the Haar pairings is a definite
`K_c`-invariant form for which real directions act skew-adjointly, and a sum of squares of
real compact directions is self-adjoint and locally finite.
-/

noncomputable section

open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "Pc" => harrisUnitaryStabilizerPair n I d

/-- A subspace of the smooth functions on `Δ \ G¹` is an additive group. The instance is
stated explicitly because instance search does not find `Submodule.addCommGroup` for a
subspace of a subspace. -/
local instance harrisUnitarySmoothSubmoduleAddCommGroup (Δ : Subgroup (HarrisUnitaryGroup n I d))
    (S : Submodule ℂ (harrisUnitarySmoothQuotient n I d Δ)) : AddCommGroup S :=
  Submodule.addCommGroup S

/-- A sum of squares of skew-adjoint operators is self-adjoint for a sesquilinear form. -/
theorem sesqForm_sum_sq_selfAdjoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) {J : Type*} [Fintype J] (T : J → Module.End ℂ V)
    (hT : ∀ j x y, B (T j x) y = -B x (T j y)) (x y : V) :
    B ((∑ j, T j ^ 2) x) y = B x ((∑ j, T j ^ 2) y) := by
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_two, Module.End.mul_apply, hT, hT, neg_neg, Module.End.mul_apply]

/-! ## One quotient -/

section One

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

/-- The compact-finite smooth functions on `Δ \ G¹`. -/
def harrisUnitaryFiniteSmooth : Submodule ℂ (harrisUnitarySmoothQuotient n I d Δ) :=
  (FiniteVectors.subrepresentation (harrisUnitarySmoothCompactAction n I d Δ)).toSubmodule

theorem mem_harrisUnitaryFiniteSmooth {f : harrisUnitarySmoothQuotient n I d Δ} :
    f ∈ harrisUnitaryFiniteSmooth Δ ↔
      FiniteVectors.IsFiniteVector (harrisUnitarySmoothCompactAction n I d Δ) f :=
  Iff.rfl

theorem harrisUnitaryFiniteSmooth_compact (k : Kc) (f : harrisUnitarySmoothQuotient n I d Δ)
    (hf : f ∈ harrisUnitaryFiniteSmooth Δ) :
    harrisUnitarySmoothCompactAction n I d Δ k f ∈ harrisUnitaryFiniteSmooth Δ :=
  (FiniteVectors.subrepresentation (harrisUnitarySmoothCompactAction n I d Δ)).apply_mem_toSubmodule
    k hf

theorem harrisUnitaryFiniteSmooth_lie (hn : 0 < n) (X : 𝔤¹)
    (f : harrisUnitarySmoothQuotient n I d Δ) (hf : f ∈ harrisUnitaryFiniteSmooth Δ) :
    harrisUnitarySmoothDifferential Δ X f ∈ harrisUnitaryFiniteSmooth Δ :=
  isFiniteVector_lie hn (isHarrisUnitarySmoothQuotientDifferential Δ) hf X

/-- Right translation by `K_c` on the compact-finite smooth functions. -/
def harrisUnitaryFiniteSmoothCompactAction :
    Representation ℂ Kc (harrisUnitaryFiniteSmooth Δ) :=
  harrisUnitaryRestrictCompact (harrisUnitaryFiniteSmooth Δ)
    (harrisUnitaryFiniteSmooth_compact Δ)

/-- The complexified differential on the compact-finite smooth functions. -/
def harrisUnitaryFiniteSmoothDifferential (hn : 0 < n) :
    𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitaryFiniteSmooth Δ) :=
  restrictLieAction (harrisUnitarySmoothDifferential Δ) (harrisUnitaryFiniteSmooth Δ)
    (harrisUnitaryFiniteSmooth_lie Δ hn)

theorem harrisUnitaryFiniteSmooth_isGKModule (hn : 0 < n) :
    (Pc).IsGKModule (harrisUnitaryFiniteSmoothCompactAction Δ)
      (harrisUnitaryFiniteSmoothDifferential Δ hn) :=
  harrisUnitaryStabilizerPair_isGKModule_restrict (harrisUnitaryFiniteSmooth Δ) hn
    (isHarrisUnitarySmoothQuotientDifferential Δ) (harrisUnitaryFiniteSmooth_compact Δ)
    (harrisUnitaryFiniteSmooth_lie Δ hn) fun _ hv => hv

/-- The inclusion of the compact-finite smooth functions as a coefficient intertwiner. -/
def harrisUnitaryFiniteSmoothInclusion (hn : 0 < n) :
    coefficientIntertwiners (harrisUnitaryFiniteSmoothCompactAction Δ)
      (harrisUnitaryFiniteSmoothDifferential Δ hn) (harrisUnitarySmoothCompactAction n I d Δ)
      (harrisUnitarySmoothDifferential Δ) :=
  ⟨(harrisUnitaryFiniteSmooth Δ).subtype,
    mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- A real direction acts skew-adjointly for the Haar pairing. -/
theorem harrisUnitaryQuotientHaarPairing_differential_real
    (hΔ : IsDiscrete (Δ : Set (HarrisUnitaryGroup n I d))) [CompactSpace (LeftQuotient Δ)]
    (Y : 𝔤₀) (f g : harrisUnitarySmoothQuotient n I d Δ) :
    harrisUnitaryQuotientHaarPairing Δ hΔ
        (harrisUnitarySmoothDifferential Δ (HarrisUnitaryLieAlgebra.mk (Y : M)) f) g =
      -harrisUnitaryQuotientHaarPairing Δ hΔ f
        (harrisUnitarySmoothDifferential Δ (HarrisUnitaryLieAlgebra.mk (Y : M)) g) := by
  rw [harrisUnitarySmoothDifferential_real]
  exact harrisUnitaryQuotientHaarPairing_realRightAction Δ hΔ Y f g

end One

/-! ## A finite family of quotients -/

variable {ι : Type} (Δ : ι → Subgroup (HarrisUnitaryGroup n I d))

/-- Componentwise right translation by `K_c` on a family of smooth quotient functions. -/
abbrev harrisUnitaryFamilyCompactAction :
    Representation ℂ Kc (∀ i, harrisUnitarySmoothQuotient n I d (Δ i)) :=
  piRepresentation fun i => harrisUnitarySmoothCompactAction n I d (Δ i)

/-- The componentwise complexified differential on a family of smooth quotient functions. -/
abbrev harrisUnitaryFamilyDifferential :
    𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ (∀ i, harrisUnitarySmoothQuotient n I d (Δ i)) :=
  piLieAction fun i => harrisUnitarySmoothDifferential (Δ i)

/-- Componentwise right translation by `K_c` on the compact-finite functions. -/
abbrev harrisUnitaryFiniteFamilyCompactAction :
    Representation ℂ Kc (∀ i, harrisUnitaryFiniteSmooth (Δ i)) :=
  piRepresentation fun i => harrisUnitaryFiniteSmoothCompactAction (Δ i)

/-- The componentwise complexified differential on the compact-finite functions. -/
abbrev harrisUnitaryFiniteFamilyDifferential (hn : 0 < n) :
    𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ (∀ i, harrisUnitaryFiniteSmooth (Δ i)) :=
  piLieAction fun i => harrisUnitaryFiniteSmoothDifferential (Δ i) hn

theorem harrisUnitaryFiniteFamily_isGKModule [Finite ι] (hn : 0 < n) :
    (Pc).IsGKModule (harrisUnitaryFiniteFamilyCompactAction Δ)
      (harrisUnitaryFiniteFamilyDifferential Δ hn) :=
  IsGKModule.pi Pc fun i => harrisUnitaryFiniteSmooth_isGKModule (Δ i) hn

/-- The inclusion of the compact-finite functions into all smooth functions of the family. -/
def harrisUnitaryFiniteFamilyInclusion (hn : 0 < n) :
    coefficientIntertwiners (harrisUnitaryFiniteFamilyCompactAction Δ)
      (harrisUnitaryFiniteFamilyDifferential Δ hn) (harrisUnitaryFamilyCompactAction Δ)
      (harrisUnitaryFamilyDifferential Δ) :=
  piMapCoefficientIntertwiners fun i => harrisUnitaryFiniteSmoothInclusion (Δ i) hn

@[simp]
theorem harrisUnitaryFiniteFamilyInclusion_apply (hn : 0 < n)
    (v : ∀ i, harrisUnitaryFiniteSmooth (Δ i)) (i : ι) :
    (harrisUnitaryFiniteFamilyInclusion Δ hn).1 v i = (v i : harrisUnitarySmoothQuotient n I d (Δ i)) :=
  rfl

theorem harrisUnitaryFiniteFamilyInclusion_injective (hn : 0 < n) :
    Function.Injective (harrisUnitaryFiniteFamilyInclusion Δ hn).1 := by
  intro v w h
  funext i
  exact Subtype.ext (congrFun h i)

/-- Every compact-finite vector of the family lies in the image of the compact-finite
functions. -/
theorem mem_range_harrisUnitaryFiniteFamilyInclusion (hn : 0 < n)
    (v : ∀ i, harrisUnitarySmoothQuotient n I d (Δ i))
    (hv : FiniteVectors.IsFiniteVector (harrisUnitaryFamilyCompactAction Δ) v) :
    v ∈ LinearMap.range (harrisUnitaryFiniteFamilyInclusion Δ hn).1 :=
  ⟨fun i => ⟨v i, IsFiniteVector.pi_apply _ hv i⟩, rfl⟩

/-! ## The pairing and the compact Casimir operator -/

variable [Fintype ι] (hΔ : ∀ i, IsDiscrete (Δ i : Set (HarrisUnitaryGroup n I d)))
  [∀ i, CompactSpace (LeftQuotient (Δ i))]

/-- The sum of the Haar pairings of the components, on compact-finite functions. -/
def harrisUnitaryFiniteFamilyPairing :
    (∀ i, harrisUnitaryFiniteSmooth (Δ i)) →ₗ[ℂ] (∀ i, harrisUnitaryFiniteSmooth (Δ i)) →ₗ⋆[ℂ] ℂ :=
  ∑ i, ((harrisUnitaryQuotientHaarPairing (Δ i) (hΔ i)).comp
    ((harrisUnitaryFiniteSmooth (Δ i)).subtype ∘ₗ LinearMap.proj i)).compl₂
    ((harrisUnitaryFiniteSmooth (Δ i)).subtype ∘ₗ LinearMap.proj i)

theorem harrisUnitaryFiniteFamilyPairing_apply (v w : ∀ i, harrisUnitaryFiniteSmooth (Δ i)) :
    harrisUnitaryFiniteFamilyPairing Δ hΔ v w =
      ∑ i, harrisUnitaryQuotientHaarPairing (Δ i) (hΔ i) (v i) (w i) := by
  simp only [harrisUnitaryFiniteFamilyPairing, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]

theorem harrisUnitaryFiniteFamilyPairing_definite (v : ∀ i, harrisUnitaryFiniteSmooth (Δ i))
    (hv : harrisUnitaryFiniteFamilyPairing Δ hΔ v v = 0) : v = 0 := by
  rw [harrisUnitaryFiniteFamilyPairing_apply] at hv
  have hr := congrArg Complex.re hv
  rw [Complex.re_sum, Complex.zero_re] at hr
  have hnonneg (i : ι) : 0 ≤ (harrisUnitaryQuotientHaarPairing (Δ i) (hΔ i) (v i) (v i)).re :=
    harrisUnitaryQuotientHaarPairing_re_nonneg _ _ _
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp hr i (Finset.mem_univ _)
  exact Subtype.ext (harrisUnitaryQuotientHaarPairing_eq_zero_of_re_eq_zero _ _ _ h)

theorem harrisUnitaryFiniteFamilyPairing_compact (k : Kc)
    (v w : ∀ i, harrisUnitaryFiniteSmooth (Δ i)) :
    harrisUnitaryFiniteFamilyPairing Δ hΔ (harrisUnitaryFiniteFamilyCompactAction Δ k v)
        (harrisUnitaryFiniteFamilyCompactAction Δ k w) =
      harrisUnitaryFiniteFamilyPairing Δ hΔ v w := by
  rw [harrisUnitaryFiniteFamilyPairing_apply, harrisUnitaryFiniteFamilyPairing_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact harrisUnitaryQuotientHaarPairing_compactAction (Δ i) (hΔ i) k (v i) (w i)

/-- A real direction acts skew-adjointly for the family pairing. -/
theorem harrisUnitaryFiniteFamilyPairing_real (hn : 0 < n) (Y : 𝔤₀)
    (v w : ∀ i, harrisUnitaryFiniteSmooth (Δ i)) :
    harrisUnitaryFiniteFamilyPairing Δ hΔ
        (harrisUnitaryFiniteFamilyDifferential Δ hn (HarrisUnitaryLieAlgebra.mk (Y : M)) v) w =
      -harrisUnitaryFiniteFamilyPairing Δ hΔ v
        (harrisUnitaryFiniteFamilyDifferential Δ hn (HarrisUnitaryLieAlgebra.mk (Y : M)) w) := by
  rw [harrisUnitaryFiniteFamilyPairing_apply, harrisUnitaryFiniteFamilyPairing_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact harrisUnitaryQuotientHaarPairing_differential_real (Δ i) (hΔ i) Y (v i) (w i)

/-- Every direction of the complex Lie algebra has an adjoint for the family pairing. -/
theorem harrisUnitaryFiniteFamilyPairing_lie (hn : 0 < n) (X : 𝔤¹) :
    ∃ (Y : 𝔤¹) (c : ℂ), ∀ v w,
      harrisUnitaryFiniteFamilyPairing Δ hΔ (harrisUnitaryFiniteFamilyDifferential Δ hn X v) w =
        harrisUnitaryFiniteFamilyPairing Δ hΔ v (harrisUnitaryFiniteFamilyDifferential Δ hn Y w) +
          c * harrisUnitaryFiniteFamilyPairing Δ hΔ v w := by
  obtain ⟨Y, Z, rfl⟩ := exists_harrisUnitaryRealDirections (d := d) X
  refine ⟨-HarrisUnitaryLieAlgebra.mk (Y : M) + (-Complex.I) • HarrisUnitaryLieAlgebra.mk (Z : M),
    0, fun v w => ?_⟩
  simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, map_smulₛₗ, zero_mul, add_zero, smul_eq_mul,
    harrisUnitaryFiniteFamilyPairing_real Δ hΔ hn, Complex.conj_I]
  ring

/-- The operator `∑_j (Y_j)²` for finitely many real directions `Y_j`. -/
def harrisUnitaryFiniteFamilyCasimir (hn : 0 < n) {J : Type} [Fintype J] (Y : J → 𝔤₀) :
    Module.End ℂ (∀ i, harrisUnitaryFiniteSmooth (Δ i)) :=
  ∑ j, harrisUnitaryFiniteFamilyDifferential Δ hn (HarrisUnitaryLieAlgebra.mk (Y j : M)) ^ 2

/-- A sum of squares of real directions is self-adjoint for the family pairing. -/
theorem harrisUnitaryFiniteFamilyCasimir_selfAdjoint (hn : 0 < n) {J : Type} [Fintype J]
    (Y : J → 𝔤₀) (v w : ∀ i, harrisUnitaryFiniteSmooth (Δ i)) :
    harrisUnitaryFiniteFamilyPairing Δ hΔ (harrisUnitaryFiniteFamilyCasimir Δ hn Y v) w =
      harrisUnitaryFiniteFamilyPairing Δ hΔ v (harrisUnitaryFiniteFamilyCasimir Δ hn Y w) := by
  exact sesqForm_sum_sq_selfAdjoint (harrisUnitaryFiniteFamilyPairing Δ hΔ)
    (fun j => harrisUnitaryFiniteFamilyDifferential Δ hn (HarrisUnitaryLieAlgebra.mk (Y j : M)))
    (fun j => harrisUnitaryFiniteFamilyPairing_real Δ hΔ hn (Y j)) v w

omit [∀ i, CompactSpace (LeftQuotient (Δ i))] in
/-- A sum of squares of real compact directions is locally finite on compact-finite
functions. -/
theorem harrisUnitaryFiniteFamilyCasimir_locallyFinite (hn : 0 < n) {J : Type} [Fintype J]
    (Y : J → 𝔤₀) (hY : ∀ j, HarrisUnitaryLieAlgebra.mk (Y j : M) ∈ harrisUnitaryCompactLie n I d)
    (v : ∀ i, harrisUnitaryFiniteSmooth (Δ i)) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval (harrisUnitaryFiniteFamilyCasimir Δ hn Y) p v = 0 :=
  (harrisUnitaryFiniteFamily_isGKModule Δ hn).exists_monic_aeval_sum_sq_eq_zero
    (harrisUnitaryStabilizerPair_isCompatible hn) (fun j => HarrisUnitaryLieAlgebra.mk (Y j : M))
    hY v

end Langlands.Shimura
