import Langlands.Endoscopy.Weighted.DiagramFrameEndoscopic
import Langlands.GroupScheme.Rational.TorusCentralizerImage
import Langlands.GroupScheme.CentralIsogeny.TorusLift
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension

/-! # Transport of the endoscopic split component through the fixed torus -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.Endoscopic
open GroupScheme CharZeroLocalField DiagramIsogenyExp
open Langlands.Endoscopy.Weighted.Unramified
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
attribute [local instance] diagramTopology affineS affineU affineW

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} (Q : P.Endoscopic I) (L : P.Logarithm I)

/-- The closed image of the norm on the endoscopic split component.
Projection by the fixed-to-quotient isogeny goes back to that component. -/
structure Direction where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  a : T.toGrp ⟶ P.W.toGrp
  split : IsSplitSubtorus a
  lift : Q.A.toGrp ⟶ T.toGrp
  dominant : IsSchemeTheoreticallyDominant lift.hom.hom.left
  norm : lift ≫ a = Q.z ≫ L.norm.r
  project : T.toGrp ⟶ Q.A.toGrp
  isogeny : IsIsogeny project
  square : a ≫ P.w ≫ P.π = project ≫ Q.z
  composite : lift ≫ project = CommGroupScheme.groupHom (L.period • 𝟙 Q.A)

theorem exists_direction : Nonempty (Q.Direction L) := by
  let q := P.w ≫ P.π
  let d := Q.split.1.dominantFactorization (Q.z ≫ L.norm.r)
  have hf := d.dominant
  have hpower : d.factor ≫ d.inclusion ≫ q = multiplication Q.A.toGrp (L.period : ℤ) ≫ Q.z := by
    rw [← Category.assoc, d.factor_comp, Category.assoc, multiplication_naturality]
    change Q.z ≫ (L.norm.r ≫ P.w ≫ P.π) = _
    rw [L.norm.right, multiplication, zpow_natCast]
    rfl
  have hz : (SubgroupFunctor.range Q.z).IsRepresentedBy Q.z := ⟨Q.split.2.mono_overHom, rfl⟩
  have hle : SubgroupFunctor.range (d.inclusion ≫ q) ≤ SubgroupFunctor.range Q.z := by
    apply (SubgroupFunctor.range_comp_le_iff_of_isSchemeTheoreticallyDominant d.factor _ _ Q.split.2).mp
    rw [hpower]
    exact SubgroupFunctor.range_comp_le _ _
  let f := hz.factorHom (d.inclusion ≫ q) hle
  have hsq : f ≫ Q.z = d.inclusion ≫ q := hz.factorHom_comp _ _
  have he : d.factor ≫ f = multiplication Q.A.toGrp (L.period : ℤ) := by
    apply hz.hom_ext
    rw [Category.assoc, hsq, hpower]
  have hs : Surjective (d.factor.hom.hom.left ≫ f.hom.hom.left) := by
    change Surjective (d.factor ≫ f).hom.hom.left
    rw [he]
    exact (Q.split.1.isTorus.flat_and_surjective_multiplication
      (n := (L.period : ℤ)) (Int.natCast_ne_zero.mpr L.positive.ne')).2
  have hsurj := Surjective.of_comp d.factor.hom.hom.left f.hom.hom.left
  have : IsFinite q.hom.hom.left := L.norm.isogeny.isFinite
  have : IsClosedImmersion d.inclusion.hom.hom.left := d.isSplitSubtorus.2
  have : IsClosedImmersion Q.z.hom.hom.left := Q.split.2
  have hfin : IsFinite (f.hom.hom.left ≫ Q.z.hom.hom.left) := by
    change IsFinite (f ≫ Q.z).hom.hom.left
    rw [hsq]
    change IsFinite (d.inclusion.hom.hom.left ≫ q.hom.hom.left)
    infer_instance
  refine ⟨⟨d.image, d.inclusion, d.isSplitSubtorus, d.factor, hf, d.factor_comp, f,
    ⟨IsFinite.of_comp _ Q.z.hom.hom.left,
      d.isSplitSubtorus.1.isTorus.flat_of_surjective_hom Q.split.1.isTorus f hsurj, hsurj⟩,
    hsq.symm, ?_⟩⟩
  rw [he, multiplication, zpow_natCast]
  rfl

namespace Direction
variable {Q L} (R : Q.Direction L)
local instance affA : IsAffineHom Q.A.toGrp.X.hom := Q.split.1.isAffineHom
local instance affT : IsAffineHom R.T.toGrp.X.hom := R.split.1.isAffineHom

/-- The Levi can be defined directly from the norm on the split component. -/
theorem centralizer {H : GroupScheme (Spec (CommRingCat.of F))} [IsSeparated H.X.hom]
    (b : P.W.toGrp ⟶ H) : torusCentralizer (R.a ≫ b) = torusCentralizer (Q.z ≫ L.norm.r ≫ b) := by
  have : IsAffine Q.A.toGrp.X.left := isAffine_of_isAffineHom Q.A.toGrp.X.hom
  have : IsAffine R.T.toGrp.X.left := isAffine_of_isAffineHom R.T.toGrp.X.hom
  have := R.dominant
  rw [← torusCentralizer_comp_eq_of_isSchemeTheoreticallyDominant R.lift (R.a ≫ b),
    ← Category.assoc, R.norm, Category.assoc]

theorem project_bijective : Function.Bijective (Lie.targetMapLinear R.project F) := by
  have := Q.split.1.smooth
  have := R.split.1.smooth
  have := Lie.finiteDimensional_lieKernel Q.A.toGrp
  have := Lie.finiteDimensional_lieKernel R.T.toGrp
  have hdim := Lie.finrank_kernel_eq_of_isogeny R.project R.isogeny
  have : Mono R.a.hom.hom := R.split.2.mono_overHom
  have hi : Function.Injective (Lie.targetMapLinear R.project F) := by
    intro x y h
    apply Lie.targetMapLinear_injective R.a F
    apply L.norm.j.symm.injective
    change L.norm.j.symm.toLinearMap _ = L.norm.j.symm.toLinearMap _
    rw [L.norm.forward, ← targetMapLinear_comp_apply, ← targetMapLinear_comp_apply,
      R.square, targetMapLinear_comp_apply, targetMapLinear_comp_apply, h]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

/-- The Lie map in the direction from the endoscopic torus to the fixed torus. -/
def inverse : Additive (lieKernel Q.A.toGrp F) ≃ₗ[F] Additive (lieKernel R.T.toGrp F) :=
  (LinearEquiv.ofBijective (Lie.targetMapLinear R.project F) R.project_bijective).symm

theorem inverse_image (u : Additive (lieKernel Q.A.toGrp F)) :
    Lie.targetMapLinear R.a F (R.inverse u) = L.norm.j (Lie.targetMapLinear Q.z F u) := by
  apply L.norm.j.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change L.norm.j.symm.toLinearMap _ = _
  rw [L.norm.forward, ← targetMapLinear_comp_apply, R.square, targetMapLinear_comp_apply]
  exact congrArg (Lie.targetMapLinear Q.z F) (R.inverse.symm_apply_apply u)

theorem period_inverse (u : Additive (lieKernel Q.A.toGrp F)) :
    (L.period : F) • R.inverse u = Lie.targetMapLinear R.lift F u := by
  apply R.project_bijective.1
  rw [map_smul, ← targetMapLinear_comp_apply, R.composite, targetMapLinear_nsmul,
    ← Nat.cast_smul_eq_nsmul F]
  exact congrArg ((L.period : F) • ·) (R.inverse.symm_apply_apply u)

end Direction
end Langlands.Endoscopy.Weighted.DiagramFrame.Endoscopic
