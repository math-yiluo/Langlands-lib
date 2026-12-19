import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Rational.ActionLieRigidity
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Reductive.NormalCentralizer
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.Absolute.KernelMaximalTorusUnipotent
import Langlands.GroupScheme.GeneralLinearSmoothProof

/-! # The adjoint kernel in characteristic zero -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme GroupScheme.Lie

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {d : ℕ} (c : FiniteCoordinates G d)

private theorem central_affine {A : CommAlgCat.{u} (CommRingCat.of k)}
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

private theorem central_kernel :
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
  rw [← Category.assoc, MonObj.comp_one, central_affine c ((center G).comp_mem a hg)]

variable [CharZero k] [Smooth G.X.hom] [ConnectedSpace G.X.left]

private theorem full_centralizer {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] (i : H ⟶ G) (hi : i ≫ adjointRepresentation c = 0) :
    (AutomorphicAction.conjugation i).fixedSubgroup = ⊤ := by
  obtain ⟨C, j, hj, hc⟩ := fieldFixedSubgroupRepresentability k H G inferInstance
    (AutomorphicAction.conjugation i)
  let : IsClosedImmersion j.hom.hom.left := hc
  have ha : IsAffineHom C.X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  have ht : LocallyOfFiniteType C.X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  apply RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top j hj hc
    (affineCartierSmooth k C ha ht)
  rw [AutomorphicAction.tangentSubmodule_fixedSubgroup]
  apply top_unique
  intro X _ A _ _ t
  rw [AutomorphicAction.differential_conjugation]
  let S := CommAlgCat.of (CommRingCat.of k) A
  apply (c.equiv S).injective
  rw [← adjointRepresentation_affineAction]
  have he : (adjointRepresentation c).restrict i = MatrixRepresentation.trivial H (Fin d) := hi
  have hv := congrArg (fun ρ => ρ.affineAction S t) he
  rw [MatrixRepresentation.affineAction_restrict, MatrixRepresentation.trivial_affineAction] at hv
  rw [hv]
  rfl

/-- The adjoint representation of a smooth connected affine group in
characteristic zero has scheme-theoretic kernel the center. -/
theorem kernel_eq_center :
    SubgroupFunctor.range (kernelι (adjointRepresentation c)) = center G := by
  refine le_antisymm ?_ (central_kernel c)
  let : IsAffineHom (GeneralLinear.groupScheme (Fin d) (CommRingCat.of k)).X.hom :=
    GeneralLinear.isAffineHom_groupScheme _ _
  let i := kernelι (adjointRepresentation c)
  let : IsClosedImmersion i.hom.hom.left := kernelι_isClosedImmersion _
  let : IsAffineHom (kernel (adjointRepresentation c)).X.hom := by
    rw [← i.hom.hom.w]
    infer_instance
  have he := full_centralizer c i (kernelι_comp_eq_zero _)
  rintro T _ ⟨x, rfl⟩ U a g
  change T ⟶ (kernel (adjointRepresentation c)).X at x
  have hg : g ∈ (AutomorphicAction.conjugation i).fixedSubgroup.carrier U := by
    rw [he]
    trivial
  change Commute (a ≫ x ≫ i.hom.hom) g
  rw [← Category.assoc]
  simpa only [Category.id_comp] using
    (mem_conjugation_fixedSubgroup_iff i g).mp hg U (𝟙 U) (a ≫ x)

end Langlands.Endoscopy.Weighted.IntegralExponential
