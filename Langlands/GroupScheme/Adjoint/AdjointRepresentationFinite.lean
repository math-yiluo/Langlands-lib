import Langlands.GroupScheme.Lie.SmoothAdjointKernelCenterQuotientProof
import Langlands.GroupScheme.Adjoint.Quotient
import Langlands.GroupScheme.FactoredKernel
import Langlands.GroupScheme.FppfHomDescent
import Langlands.GroupScheme.AffineQuotientReduction
import Langlands.GroupScheme.HopfPrimitiveQuotient
import Langlands.GroupScheme.Reductive.UnipotentQuotient
import Langlands.GroupScheme.Reductive.UnipotentPointKernel
import Langlands.GroupScheme.Rational.UnipotentProductBound
import Langlands.GroupScheme.IntegralLinearEmbedding.ClosedEmbedding
import Langlands.GroupScheme.SmoothConnectedFiniteKernel
import Langlands.GroupScheme.GeneralLinearSmoothProof

/-! # The adjoint representation on the adjoint quotient is finite -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme

namespace Lie

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {d : ℕ} (c : FiniteCoordinates G d)

/-- A central affine point acts trivially in the adjoint representation. -/
theorem adjointRepresentation_center_affinePoint {A : CommAlgCat.{u} (CommRingCat.of k)}
    {g : G.affinePoints A} (hg : g ∈ (center G).carrier _) :
    g ≫ (adjointRepresentation c).hom.hom = 1 := by
  apply (GeneralLinear.affinePointsEquiv (Fin d) (CommRingCat.of k) A).injective
  rw [map_one]
  change (adjointRepresentation c).affineMatrix A g = 1
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  obtain ⟨X, rfl⟩ := (c.equiv A).surjective v
  change (adjointRepresentation c).affineAction A g (c.equiv A X) =
    (1 : Matrix (Fin d) (Fin d) A) *ᵥ c.equiv A X
  rw [Matrix.one_mulVec, adjointRepresentation_affineAction]
  apply congrArg (c.equiv A)
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val]
  have hc : Commute (constant G g) X.toMul.val :=
    commute_of_mem_center ((center G).comp_mem _ hg) _
  rw [hc.eq, mul_inv_cancel_right]

/-- The full scheme-theoretic centre lies in the full kernel of the adjoint
representation, in every characteristic. -/
theorem center_le_range_kernelι_adjointRepresentation :
    center G ≤ SubgroupFunctor.range (kernelι (adjointRepresentation c)) := by
  intro T g hg
  rw [mem_range_kernelι_iff]
  apply Over.OverMorphism.ext
  refine Scheme.Cover.hom_ext T.left.affineOpenCover.openCover _ _ fun j => ?_
  let : Algebra k (T.left.affineOpenCover.X j) :=
    (Spec.preimage (T.left.affineOpenCover.f j ≫ T.hom)).hom.toAlgebra
  let A := CommAlgCat.of (CommRingCat.of k) (T.left.affineOpenCover.X j)
  let a : (algSpec (CommRingCat.of k)).obj (op A) ⟶ T :=
    Over.homMk (T.left.affineOpenCover.f j) (by
      change _ = Spec.map (CommRingCat.ofHom (algebraMap k _))
      exact (Spec.map_preimage _).symm)
  change (a ≫ g ≫ (adjointRepresentation c).hom.hom).left = (a ≫ 1).left
  rw [← Category.assoc, MonObj.comp_one,
    adjointRepresentation_center_affinePoint c ((center G).comp_mem a hg)]

/-- The adjoint representation kills the full centre. -/
theorem killsCenter_adjointRepresentation : KillsCenter (adjointRepresentation c) :=
  fun T x hx => (mem_range_kernelι_iff _ x).1
    (center_le_range_kernelι_adjointRepresentation c T hx)

end Lie

namespace IsAdjointQuotient

variable {k : Type u} [Field k] {G A : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {q : G ⟶ A} (hq : IsAdjointQuotient q)
  {d : ℕ} (c : Lie.FiniteCoordinates G d)

/-- The adjoint representation of `G`, descended to the adjoint quotient. -/
def adjointDesc : A ⟶ GeneralLinear.groupScheme (Fin d) (CommRingCat.of k) :=
  hq.desc (Lie.adjointRepresentation c) (Lie.killsCenter_adjointRepresentation c)

/-- The descended adjoint representation recovers the adjoint representation. -/
@[reassoc]
theorem comp_adjointDesc : q ≫ hq.adjointDesc c = Lie.adjointRepresentation c :=
  hq.comp_desc _ _

/-- The full kernel of the descended adjoint representation is unipotent. -/
theorem isUnipotent_kernel_adjointDesc : IsUnipotent (kernel (hq.adjointDesc c)) := by
  have hG := hq.isConnectedReductive
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let : Flat q.hom.hom.left := hq.flat
  let : Surjective q.hom.hom.left := hq.surjective
  obtain ⟨Q, p, -, -, ⟨hpf, hps, hpl, hpk⟩, hQ⟩ :=
    Lie.smoothAdjointKernelCenterQuotient k G d c
  let : Flat p.hom.hom.left := hpf
  let : Surjective p.hom.hom.left := hps
  let : LocallyOfFinitePresentation p.hom.hom.left := hpl
  let r := FactoredKernel.map (Lie.adjointRepresentation c) q (hq.adjointDesc c)
    (hq.comp_adjointDesc c)
  let : Flat r.hom.hom.left :=
    MorphismProperty.of_isPullback (FactoredKernel.isPullback_scheme _ _ _ _)
      (inferInstance : Flat q.hom.hom.left)
  let : Surjective r.hom.hom.left := inferInstance
  have hk : kernelι p ≫ r = 0 := by
    apply AffineQuotient.kernelι_comp_eq_zero
    rw [hpk]
    intro T x hx
    rw [mem_range_kernelι_iff]
    have h1 : (x ≫ (kernelι (Lie.adjointRepresentation c)).hom.hom) ≫ q.hom.hom = 1 :=
      (hq.mem_center_iff_comp_eq_one T _).1 hx
    have : Mono (kernelι (hq.adjointDesc c)).hom.hom := Over.mono_of_mono_left _
    apply (cancel_mono (kernelι (hq.adjointDesc c)).hom.hom).1
    rw [Category.assoc, ← Grp.comp_hom_hom, FactoredKernel.map_comp, Grp.comp_hom_hom,
      ← Category.assoc, h1, MonObj.one_comp]
  let s := FppfHomDescent.hom p r hk
  have hs : p ≫ s = r := FppfHomDescent.fac p r hk
  let : Epi r.hom.hom.left := Flat.epi_of_flat_of_surjective _
  let : Epi s.hom.hom.left := by
    have : Epi (p.hom.hom.left ≫ s.hom.hom.left) := by
      rw [← Over.comp_left, ← Grp.comp_hom_hom, hs]
      infer_instance
    exact epi_of_epi p.hom.hom.left s.hom.hom.left
  exact hQ.of_epi s

/-- The full kernel of the descended adjoint representation is finite. -/
theorem isFinite_kernel_adjointDesc : IsFinite (kernel (hq.adjointDesc c)).X.hom := by
  let hA := hq.isAdjoint.isSemisimple.isConnectedReductive
  let : IsAffineHom A.X.hom := hA.isAffineHom
  let : Smooth A.X.hom := hA.smooth
  let : IsAffineHom (GeneralLinear.groupScheme (Fin d) (CommRingCat.of k)).X.hom :=
    GeneralLinear.isAffineHom_groupScheme _ _
  obtain ⟨N, σ, hσ⟩ := IntegralLinearEmbedding.exists_isClosedSubgroup_of_pid k A
    inferInstance inferInstance inferInstance
  have hU := hq.isUnipotent_kernel_adjointDesc c
  apply hA.isFinite_of_normal_of_unipotentPointMatrices σ hσ (kernelι (hq.adjointDesc c))
    (kernelι_isClosedImmersion _) (HopfPrimitive.isNormal_range_kernelι _)
  intro T x
  exact ⟨N, MatrixRepresentation.pointMatrix_sub_one_pow_eq_zero_of_isUnipotent hU
    (σ.restrict (kernelι (hq.adjointDesc c))) T x⟩

/-- The descended adjoint representation is a finite morphism. -/
theorem isFinite_adjointDesc : IsFinite (hq.adjointDesc c).hom.hom.left := by
  let hA := hq.isAdjoint.isSemisimple.isConnectedReductive
  let : IsAffineHom A.X.hom := hA.isAffineHom
  let : Smooth A.X.hom := hA.smooth
  let : ConnectedSpace A.X.left := hA.connectedSpace
  let : IsAffineHom (GeneralLinear.groupScheme (Fin d) (CommRingCat.of k)).X.hom :=
    GeneralLinear.isAffineHom_groupScheme _ _
  let : Smooth (GeneralLinear.groupScheme (Fin d) (CommRingCat.of k)).X.hom :=
    GeneralLinear.smoothStatement _ _
  let : IsFinite (kernel (hq.adjointDesc c)).X.hom := hq.isFinite_kernel_adjointDesc c
  exact isFinite_hom_of_finite_kernel _

end IsAdjointQuotient

end Langlands.GroupScheme
