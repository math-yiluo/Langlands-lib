import Langlands.Endoscopy.LieTrace.OrdinaryBounds
import Langlands.Endoscopy.Weighted.LocalFamilyCosets
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof

/-! # Rational torus charts for geometrically toral Lie algebra elements -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
namespace TorusChartsProof
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality LieKernel _root_.Polynomial
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Semisimplicity descends because separability of the minimal polynomial of
each tangent matrix can be tested after extending the ground field. -/
theorem semisimple_of_extension {x : lieKernel G F}
    (hx : Lie.IsSemisimpleElement ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)
      (Lie.kernelFieldExtension (K := K) G x)) : Lie.IsSemisimpleElement G x := by
  intro n ρ
  have ht := hx n (ρ.baseChange (algebraBaseMap F K))
  rw [MatrixRepresentation.tangentMatrix_baseChange] at ht
  have he : Lie.kernelBaseChangeEquiv F K G K (Lie.kernelFieldExtension (K := K) G x) =
      lieKernelMap G (Algebra.ofId F K) x :=
    (Lie.kernelBaseChangeEquiv F K G K).apply_symm_apply _
  rw [he, MatrixRepresentation.tangentMatrix_naturality] at ht
  apply Lie.isGeometricallySemisimpleMatrix_of_separable_aeval_eq_zero _ _
    (minpoly.aeval F (ρ.tangentMatrix F x))
  rw [← separable_map (algebraMap F K), SeparableSlice.minpoly_map]
  exact SeparableSlice.separable_minpoly ht

/-- A semisimple element is contained in a rational maximal torus, by the
common torus theorem for a singleton. -/
theorem chart_of_semisimple [CharZero F] [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (x : Space G) (hx : Lie.IsSemisimpleElement G x.toMul) : Nonempty (TorusChart x) := by
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨S, i, hi, hs⟩ := Lie.exists_isMaximalTorus_forall_tangent_of_pairwise
    1 G [x.toMul] rfl (by simpa using hx) (by simp)
  obtain ⟨t, ht⟩ := hs x.toMul (by simp)
  exact ⟨S, i, hi, t, ht⟩
end

/-- Rational torus charts for all geometrically toral elements. -/
theorem torusCharts : TorusChartsStatement.{u} := by
  intro F K _ _ _ _ _ G _ _ hG T i hi x g v hg
  let B := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
  let e := B.innerIso (GeometricLie.sectionOver K g)
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have hs := hi.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have he := GeometricLie.kernelBaseChangeEquiv_symm_adjoint_extend G g x
  rw [hg, toMul_ofMul, MulEquiv.symm_apply_apply] at he
  change Lie.targetMap i K v = Lie.targetMap e.hom K
    (Lie.kernelFieldExtension (K := K) G x.toMul) at he
  apply chart_of_semisimple hG
  apply semisimple_of_extension (K := K)
  have h := ((Lie.isSemisimpleElement_of_isSplitTorus hs v).map i).map e.inv
  rw [he, ← Lie.targetMap_comp_apply, e.hom_inv_id] at h
  have hid (y : lieKernel B K) : Lie.targetMap (𝟙 B) K y = y := by
    apply Subtype.ext
    exact Category.comp_id y.val
  rw [hid] at h
  exact h

end TorusChartsProof
export TorusChartsProof (torusCharts)
end Langlands.Endoscopy.LieTrace
