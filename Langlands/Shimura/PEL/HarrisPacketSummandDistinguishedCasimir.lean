import Langlands.Representation.Archimedean.Kostant.Center
import Langlands.Shimura.PEL.HarrisPacketCohomologyReduction
import Langlands.Shimura.Unitary.HarrisDistinguishedLieFactor
import Langlands.Shimura.Unitary.SimilitudeLieChart

/-! # The trace Casimir on the distinguished factor of a Harris summand -/

noncomputable section

open NumberField Algebra
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open LieAlgebra.SpecialLinear (sl)
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "𝔤" => D.complexLieAlgebra
local notation "𝔰" => sl (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "φ" => D.complexLieChartEquiv C
local notation "gen" => UniversalEnvelopingAlgebra.ι ℂ
local notation "cl" => slCasimirLeft ℂ (Fin n)
local notation "cr" => slCasimirRight ℂ (Fin n)

/-- The inclusion into the actual complex Lie algebra of the traceless ideal at
the distinguished real place. -/
def harrisPacketDistinguishedLie : 𝔰 →ₗ⁅ℂ⁆ 𝔤 :=
  (φ).symm.toLieHom.comp (harrisDistinguishedLie C.distinguished)

local notation "j" => harrisPacketDistinguishedLie D C
local notation "J" => (gen).comp j

private def distinguishedCasimir : U :=
  ∑ i : Fin n × Fin n, J (cl i) * J (cr i)

private theorem distinguishedCasimir_mem_center :
    distinguishedCasimir D C ∈ Subalgebra.center ℂ U := by
  apply Kostant.mem_center_of_commute
  intro X
  let x := slProjection ℂ (Fin n) ((φ X).matrices C.distinguished)
  have hbracket (Y : 𝔰) : ⁅X, j Y⁆ = j ⁅x, Y⁆ := by
    apply (φ).injective
    simp only [harrisPacketDistinguishedLie, LieHom.comp_apply, LieEquiv.coe_toLieHom,
      LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    exact lie_harrisDistinguishedLie C.distinguished (φ X) Y
  have hgen (Y : 𝔰) : J ⁅x, Y⁆ = gen X * J Y - J Y * gen X := by
    change gen (j ⁅x, Y⁆) = _
    rw [← hbracket, LieHom.map_lie]
    rfl
  have hsum := sum_bilinear_lie_eq_zero
    ((LinearMap.mul ℂ U).compl₁₂ (J : 𝔰 →ₗ[ℂ] U) (J : 𝔰 →ₗ[ℂ] U))
    (sum_slCasimir_lie_tmul (𝕜 := ℂ) (m := Fin n)) x
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LieHom.coe_toLinearMap, hgen] at hsum
  rw [← sub_eq_zero, distinguishedCasimir, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← hsum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem lift_distinguishedCasimir {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) :
    UniversalEnvelopingAlgebra.lift ℂ π (distinguishedCasimir D C) = slCasimir (π.comp j) := by
  simp only [distinguishedCasimir, map_sum, map_mul, LieHom.comp_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, slCasimir, casimirOperator]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)

/-- Dual infinitesimal character gives equal scalar actions of the trace Casimir
on the summand and on the coefficient, restricted to the distinguished factor. -/
theorem harrisPacketSummandDistinguishedCasimir
    (hL : ∀ X : 𝔤, ∀ x ∈ S, P.lie X x ∈ S)
    (hπ : HasDualInfinitesimalCharacter D C ρ P) :
    ∃ c : ℂ, slCasimir ((restrictLieAction P.lie S hL).comp j) = c • 1 ∧
      slCasimir ((D.coefficientLie ρ).comp j) = c • 1 := by
  let z : Subalgebra.center ℂ U :=
    ⟨distinguishedCasimir D C, distinguishedCasimir_mem_center D C⟩
  obtain ⟨c, hξ, hP⟩ := hπ z
  rw [show (z : U) = distinguishedCasimir D C from rfl, lift_distinguishedCasimir] at hξ hP
  refine ⟨c, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [slCasimir, casimirOperator_apply, LieHom.comp_apply, AddSubmonoidClass.coe_finsetSum]
    change (∑ i : Fin n × Fin n, P.lie (j (cl i)) (P.lie (j (cr i)) x.val)) =
      c • x.val
    simpa only [slCasimir, casimirOperator_apply, LieHom.comp_apply, LinearMap.smul_apply,
      Module.End.one_apply] using LinearMap.congr_fun hP (x : P.finitePart.toSubmodule)
  · apply LinearMap.ext
    intro v
    let ξ := (D.coefficientLie ρ).comp j
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    have h := LinearMap.congr_fun (LinearMap.congr_fun hξ ℓ) v
    simp only [slCasimir, casimirOperator_apply, LieHom.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Module.End.one_apply] at h
    change (∑ i : Fin n × Fin n,
      (-(ξ (cl i)).dualMap) ((-(ξ (cr i)).dualMap) ℓ) v) = c • ℓ v at h
    change ℓ (slCasimir ξ v - c • v) = 0
    rw [map_sub, map_smul, sub_eq_zero, slCasimir, casimirOperator_apply, map_sum]
    change ∑ i : Fin n × Fin n, ℓ (ξ (cl i) (ξ (cr i) v)) = c • ℓ v
    have hswap : (∑ i : Fin n × Fin n, ℓ (ξ (cl i) (ξ (cr i) v))) =
        ∑ i : Fin n × Fin n, ℓ (ξ (cr i) (ξ (cl i) v)) :=
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
    rw [hswap]
    simpa only [LinearMap.neg_apply, LinearMap.dualMap_apply, neg_neg] using h

end Langlands.Shimura.KottwitzReal
