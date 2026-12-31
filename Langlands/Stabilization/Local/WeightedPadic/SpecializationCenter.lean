import Langlands.GroupScheme.Lie.SemisimpleLieAlgebraCharZeroProof
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.Endoscopy.SimultaneousTransfer.Source

/-! # Finite geometric outer order and the center of the rational Lie algebra -/

noncomputable section
open CategoryTheory AlgebraicGeometry LieAlgebra Module
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.Specialization
open GroupScheme GroupScheme.Lie Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
local notation "L" => Additive (lieKernel G F)

private theorem centralizer_top (hG : IsConnectedReductive G) {x : L}
    (hx : x ∈ LieAlgebra.center F L) : elementCentralizer G x.toMul = ⊤ := by
  let := hG.smooth
  let := hG.connectedSpace
  let c := finiteCoordinates G
  have hLie : elementCentralizerLie G x.toMul = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    apply (mem_elementCentralizerLie_iff_adjointDifferential c x.toMul y.toMul).2
    change adjointDifferentialLieHom c y (c.equiv (.of (CommRingCat.of F) F) x) = 0
    rw [adjointDifferentialLieHom_apply_bracket, hx y, map_zero]
  obtain ⟨H, j, hj, hclosed⟩ := elementCentralizer_isClosedRepresentable G x.toMul
  let : IsClosedImmersion j.hom.hom.left := hclosed
  have hA : IsAffineHom H.X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  have hft : LocallyOfFiniteType H.X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  exact RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top j hj hclosed
    (affineCartierSmooth F H hA hft) hLie

section Extension
variable (K : Type) [Field K] [Algebra F K]
local notation "b" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "H" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local instance : IsAffineHom (H).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

omit [CharZero F] in
private theorem extended_fixed (x : L) (hx : elementCentralizer G x.toMul = ⊤)
    (g : rationalPoints H) :
    targetMapLinear ((H).innerIso g).hom K (Additive.ofMul (kernelFieldExtension (K := K) G x.toMul)) =
      Additive.ofMul (kernelFieldExtension (K := K) G x.toMul) := by
  rw [targetMapLinear_innerIso]
  apply (kernelBaseChangeLinearEquiv F K G K).injective
  rw [kernelBaseChangeLinearEquiv_adjoint]
  have h : kernelBaseChangeLinearEquiv F K G K
      (Additive.ofMul (kernelFieldExtension (K := K) G x.toMul)) =
      lieKernelMapLinear G (Algebra.ofId F K) x := by
    change Additive.ofMul (kernelBaseChangeEquiv F K G K
      ((kernelBaseChangeEquiv F K G K).symm _)) = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [h]
  apply (mem_elementCentralizer_adjoint_iff G x.toMul _).mp
  rw [hx]
  exact Subgroup.mem_top _

omit [CharZero F] in
private theorem extend_iterate (β : G ≅ G) (x : L) (n : ℕ) :
    Additive.ofMul (kernelFieldExtension (K := K) G ((targetMapLinear β.hom F ^ n) x).toMul) =
    targetMapLinear ((fun e : H ≅ H => e ≪≫ (b).mapIso β)^[n] (Iso.refl _)).hom K
      (Additive.ofMul (kernelFieldExtension (K := K) G x.toMul)) := by
  induction n with
  | zero =>
    rw [pow_zero, End.one_apply, Function.iterate_zero_apply]
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (Category.comp_id _).symm
  | succ n ih =>
    rw [pow_succ', End.mul_apply, Function.iterate_succ_apply', Iso.trans_hom,
      targetMapLinear_comp, LinearMap.comp_apply, ← ih]
    exact congrArg Additive.ofMul (kernelFieldExtension_target (K := K) β.hom _)
end Extension

set_option maxHeartbeats 600000 in
theorem periodic_center (hG : IsConnectedReductive G) (β : G ≅ G)
    (hβ : FiniteGeometricOuterOrder β) (x : L) (hx : x ∈ LieAlgebra.center F L) :
    ∃ n : ℕ, 0 < n ∧ (targetMapLinear β.hom F ^ n) x = x := by
  let := hG.smooth
  obtain ⟨n, hn, t, ht⟩ := hβ
  refine ⟨n, hn, ?_⟩
  apply Additive.toMul.injective
  apply kernelFieldExtension_injective (K := AlgebraicClosure F) G
  apply Additive.ofMul.injective
  rw [extend_iterate, ht]
  exact extended_fixed (AlgebraicClosure F) x (centralizer_top hG hx) t

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.Specialization
