import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealBCAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenDual

/-! # The labelled complex Levi parameters as bounded matrix cocycles -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open Langlands.Weil.Archimedean Langlands.RealReductive
open ClassicalForm ClassicalTits ClassicalAdjoint
open SplitBC (Family points cutLabel)
open scoped _root_.Matrix

universe w
variable {n : ℕ}

/-- A uniform entry bound on a Weil homomorphism controls the matrices
and their inverses, hence gives compact closure inside `GL`. -/
theorem IsBoundedParameter.compact {H : Subgroup (GL (Fin n) ℂ)} {φ : ComplexWeil →* H}
    (h : IsBoundedParameter φ) :
    IsCompact (closure (Set.range (fun z => (φ z).val))) := by
  obtain ⟨C,hC⟩ := h
  let K : Set (Matrix (Fin n) (Fin n) ℂ) := (Metric.closedBall (0 : ℂ) C).matrix
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) C).matrix
  have hprod : IsCompact (K ×ˢ (MulOpposite.unop ⁻¹' K)) :=
    hK.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hK)
  have hb (z : ComplexWeil) : (φ z).val.val ∈ K :=
    fun i j => mem_closedBall_zero_iff.mpr (hC z i j)
  have hu := Units.isClosedEmbedding_embedProduct.isCompact_preimage hprod
  refine hu.of_isClosed_subset isClosed_closure (closure_minimal ?_ hu.isClosed)
  rintro _ ⟨z, rfl⟩
  change (φ z).val.val ∈ K ∧ ((φ z).val⁻¹).val ∈ K
  exact ⟨hb z, by simpa only [map_inv, Subgroup.coe_inv] using hb z⁻¹⟩

private theorem continuous_raw {H : Subgroup (GL (Fin n) ℂ)} {φ : ComplexWeil →* H}
    (hc : Continuous φ) : Continuous fun z => (φ z).val :=
  continuous_subtype_val.comp hc

section BC

variable (c : EvenOrthogonal.Cuts n) (b : Family)

/-- Standard representation of the complex dual in the adjoint coordinates. -/
def bcStandardMap : points (dualFamily b) n ℂ →* GL (Fin (size (BC.kind b) n)) ℂ := by
  cases b
  · exact (points .oddSO n ℂ).subtype
  · exact (points .sp n ℂ).subtype

theorem bcStandardMap_mem (x : points (dualFamily b) n ℂ) :
    bcStandardMap b x ∈ group (BC.kind b) n := by
  cases b
  · exact RealLevi.bcInclusion_mem .sp x
  · exact RealLevi.bcInclusion_mem .oddSO x

theorem bcStandardMap_levi (x : BCDualLevi c b) :
    bcStandardMap b (leviEmbedding c (dualFamily b) x) =
      bcDualMatrix b c (x.1, bcStandardMap b x.2) := by cases b <;> rfl

variable {c b} {π : HilbertRepresentation.{0,w}
  (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviSubgroup}
  {φ : ComplexWeil →* BCDualLevi c b}

/-- The cocycle of the labelled parameter in the standard dual representation. -/
def IsBCLeviParameter.adjoint (h : IsBCLeviParameter c b π φ) :
    ClassicalAdjoint.Parameter (BC.level b c) .split (1 : ComplexWeil →ₜ* ℂˣ) where
  toFun z := bcStandardMap b (leviEmbedding c (dualFamily b) (φ z))
  continuous := by
    have hc := continuous_raw h.ambient.1
    cases b <;> exact hc
  dual _ := bcStandardMap_mem b _
  levi z := by rw [bcStandardMap_levi]; exact bcDualMatrix_blocks b c _ _
  cocycle z v := by rw [map_mul, map_mul, map_mul, Units.val_mul]; simp

theorem IsBCLeviParameter.adjoint_apply (h : IsBCLeviParameter c b π φ) (z : ComplexWeil) :
    h.adjoint.toFun z = bcDualMatrix b c ((φ z).1, bcStandardMap b (φ z).2) :=
  bcStandardMap_levi c b _

theorem IsBCLeviParameter.adjoint_bounded (h : IsBCLeviParameter c b π φ) :
    h.adjoint.Bounded := by
  have hb := h.ambient.2.compact
  cases b <;> exact hb

end BC

section Even

variable {c : EvenOrthogonal.Cuts n} {π : HilbertRepresentation.{0,w}
    (specialFlag n true ℂ (isPositive_ofStar_complexMatrix _) (cutLabel .sp c.widen)
      (evenPerm_widen n true c)).pair.leviSubgroup} {φ : ComplexWeil →* EvenDualLevi c}

/-- The split even cocycle uses the widened chart, including a possible residual plane. -/
def IsEvenLeviParameter.adjoint (h : IsEvenLeviParameter c π φ) :
    ClassicalAdjoint.Parameter (evenLevel c true) .split (1 : ComplexWeil →ₜ* ℂˣ) where
  toFun z := (widenedEvenLeviEmbedding c (φ z)).val
  continuous := continuous_raw h.ambient.1
  dual z := (mem_even_group _).mpr (widenedEvenLeviEmbedding c (φ z)).property
  levi z := evenDualMatrix_blocks c true (φ z).1 ((mem_even_group _).mpr (φ z).2.property)
  cocycle z v := by rw [map_mul, map_mul, Subgroup.coe_mul, Units.val_mul]; simp; rfl

theorem IsEvenLeviParameter.adjoint_apply (h : IsEvenLeviParameter c π φ) (z : ComplexWeil) :
    h.adjoint.toFun z = evenDualMatrix c ((φ z).1, (φ z).2.val) := rfl

theorem IsEvenLeviParameter.adjoint_bounded (h : IsEvenLeviParameter c π φ) :
    h.adjoint.Bounded := h.ambient.2.compact

end Even

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
