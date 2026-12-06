import Langlands.Shimura.PEL.HarrisPacketSummandUnitaryCohomology
import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction

/-! # Infinitesimal character on the unitary Harris pair

The unitary enveloping inclusion preserves centrality because the omitted Lie
direction is central.
-/

noncomputable section

open Algebra NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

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

local notation "I" => E →+* ℝ
local notation "𝔤" => D.complexLieAlgebra
local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom
local notation "φ" => D.complexLieChartEquiv C
local notation "Z" => (φ).symm (harrisSplitCentralLieGenerator n I)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

/-- The unitary Lie inclusion induces an algebra map on enveloping algebras. -/
def harrisPacketUnitaryEnvelopingInclusion : U 𝔲 →ₐ[ℂ] U 𝔤 :=
  lift ((ι).comp j)

local notation "J" => harrisPacketUnitaryEnvelopingInclusion D C

private theorem envelopingInclusion_ι (X : 𝔲) : J (ι X) = ι (j X) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ X

private theorem splitScalar_commutes (X : 𝔤) : ⁅X, Z⁆ = 0 := by
  apply (φ).injective
  simp only [LieEquiv.coe_toLieHom]
  rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero, Ring.lie_def]
  apply HarrisLieAlgebra.ext
  · change (φ X).factor * 2 - 2 * (φ X).factor = 0
    rw [mul_comm (φ X).factor, sub_self]
  · change (φ X).matrices * 1 - 1 * (φ X).matrices = 0
    rw [mul_one, one_mul, sub_self]

private theorem splitScalar_generator_mem_center : ι Z ∈ Subalgebra.center ℂ (U 𝔤) := by
  apply Kostant.mem_center_of_commute
  intro X
  have h := (ι).map_lie X Z
  rw [splitScalar_commutes D C, map_zero, Ring.lie_def] at h
  exact sub_eq_zero.mp h.symm

/-- The unitary Lie algebra and the split central direction generate the similitude Lie algebra.
Consequently, a central enveloping-algebra element for the unitary Lie algebra stays central
under inclusion into the similitude enveloping algebra. -/
theorem harrisPacketUnitaryEnvelopingInclusion_mem_center {z : U 𝔲}
    (hz : z ∈ Subalgebra.center ℂ (U 𝔲)) : J z ∈ Subalgebra.center ℂ (U 𝔤) := by
  apply Kostant.mem_center_of_commute
  intro X
  let Y := harrisUnitaryLieProjection n I (φ X)
  let c := (φ X).factor / 2
  have hX : X = j Y + c • Z := by
    apply sub_eq_iff_eq_add'.mp
    apply (φ).injective
    simp only [LieEquiv.coe_toLieHom]
    rw [map_sub, map_smul, LieEquiv.apply_symm_apply]
    change φ X - φ ((φ).symm (harrisUnitaryLieInclusion n I Y)) = _
    rw [LieEquiv.apply_symm_apply]
    exact harrisLie_sub_unitaryProjection n I (φ X)
  have hj : ι X = J (ι Y) + c • ι Z := by
    rw [envelopingInclusion_ι, ← map_smul, ← map_add, ← hX]
  have hy : J (ι Y) * J z = J z * J (ι Y) := by
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hz (ι Y)]
  have hs : ι Z * J z = J z * ι Z :=
    (Subalgebra.mem_center_iff.mp (splitScalar_generator_mem_center D C) (J z)).symm
  rw [hj, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hy, hs]

private theorem lift_restrict {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (z : U 𝔲) : lift (π.comp j) z = lift π (J z) := by
  have h : lift (π.comp j) = (lift π).comp J := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change lift (π.comp j) (ι X) = lift π (J (ι X))
    rw [envelopingInclusion_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]
  exact congrArg (fun f : U 𝔲 →ₐ[ℂ] Module.End ℂ V => f z) h

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)

private def dualCoefficientLie : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ (ℂ ⊗[L] W)) where
  toFun X := -(D.coefficientLie ρ X).dualMap
  map_add' X Y := by
    ext f x
    simp [LinearMap.dualMap_apply, add_comm]
  map_smul' c X := by
    ext f x
    simp [LinearMap.dualMap_apply]
  map_lie' {X Y} := by
    rw [LieHom.map_lie]
    ext f x
    simp [LieRing.of_associative_ring_bracket, LinearMap.dualMap_apply, Module.End.mul_apply,
      neg_sub]

/-- The restricted summand has the same infinitesimal character as the dual of the
restricted algebraic coefficient. -/
theorem harrisPacketSummandUnitaryDualInfinitesimalCharacter
    (hL : ∀ X : 𝔤, ∀ x ∈ S, P.lie X x ∈ S)
    (hπ : HasDualInfinitesimalCharacter D C ρ P) :
    ∃ δ : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ (ℂ ⊗[L] W)),
      (∀ X : 𝔲, δ X = -(D.coefficientLie ρ (j X)).dualMap) ∧
      ∀ z : Subalgebra.center ℂ (U 𝔲), ∃ c : ℂ,
        lift δ z = c • 1 ∧ lift ((restrictLieAction P.lie S hL).comp j) z = c • 1 := by
  let δ₀ := dualCoefficientLie D ρ
  refine ⟨δ₀.comp j, fun _ => rfl, ?_⟩
  intro z
  let t : Subalgebra.center ℂ (U 𝔤) :=
    ⟨J z, harrisPacketUnitaryEnvelopingInclusion_mem_center D C z.prop⟩
  obtain ⟨c, hξ, hP⟩ := hπ t
  refine ⟨c, ?_, ?_⟩
  · rw [lift_restrict]
    exact hξ
  · rw [lift_restrict]
    let f : S →ₗ[ℂ] P.finitePart.toSubmodule := S.subtype
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (lift_intertwines (restrictLieAction P.lie S hL) P.lie f
      (fun X x => rfl) t x).trans (LinearMap.congr_fun hP (f x))

end Langlands.Shimura.KottwitzReal
