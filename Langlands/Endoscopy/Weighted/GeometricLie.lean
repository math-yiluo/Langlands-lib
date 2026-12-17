import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.Endoscopy.StableOrbit.NormalizedFamily

/-! # Geometric Levi transporters and their rational Lie endpoints -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open RationalLie StableOrbit
open scoped CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]

/-- Points of the Levi over the coefficient field. -/
abbrev Points := M.affinePoints (CommAlgCat.of F K)

/-- Coefficient automorphisms act on the tangent kernel. -/
scoped instance coefficient : MulAction (K ≃ₐ[F] K) (Additive (lieKernel M K)) where
  smul σ x := lieKernelMapLinear M σ.toAlgHom x
  one_smul x := congrArg Additive.ofMul (lieKernelMap_id M x.toMul)
  mul_smul σ τ x := congrArg Additive.ofMul (lieKernelMap_comp M τ.toAlgHom σ.toAlgHom x.toMul)

/-- The geometric Levi acts by conjugation. -/
scoped instance geometricAdjoint : MulAction (Points K M) (Additive (lieKernel M K)) where
  smul g x := GroupScheme.adjoint M K g x
  one_smul x := by
    change GroupScheme.adjoint M K 1 x = x
    rw [map_one, Module.End.one_apply]
  mul_smul g h x := by
    change GroupScheme.adjoint M K (g * h) x = _
    rw [map_mul, Module.End.mul_apply]
    rfl

scoped instance compatible : SMulDistribClass (K ≃ₐ[F] K) (Points K M)
    (Additive (lieKernel M K)) where
  smul_distrib_smul σ g x := adjoint_naturality M σ.toAlgHom g x

/-- Galois-fixed endpoints of geometric transporters. -/
abbrev Fixed := fixedPoints (K ≃ₐ[F] K) (Additive (lieKernel M K))

/-- Extension of a rational Lie vector as a fixed point. -/
def extend (x : Space M) : Fixed K M :=
  ⟨lieKernelMapLinear M (Algebra.ofId F K) x, Lie.lieKernelMapLinear_base_fixed F K M x⟩

/-- Choose each transporter from the class quotient itself. -/
def representatives (x : Space M) : LieClassPoints (Points K M) (extend K M x) where
  repr := classTransporter _ _
  class_repr := rationalClass_classTransporter

variable [LocallyOfFiniteType M.X.hom] [IsGalois F K]

/-- Descent works also for the full separable closure. -/
def fixedEquiv : Space M ≃ Fixed K M :=
  Equiv.ofBijective (extend K M) ⟨fun _ _ h =>
    Lie.lieKernelMapLinear_base_injective F K M (congrArg Subtype.val h), by
      intro x
      obtain ⟨y, hy⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K M ⟨x.val, x.property⟩
      exact ⟨y, Subtype.ext hy⟩⟩

/-- Rational endpoint in the Levi of a transporter from a rational base. -/
def endpoint (x : Space M) (g : Transporter (Points K M) (extend K M x)) : Space M :=
  (fixedEquiv K M).symm ⟨g.val • (extend K M x).val, g.property⟩

theorem extend_endpoint (x : Space M) (g : Transporter (Points K M) (extend K M x)) :
    (extend K M (endpoint K M x g)).val = g.val • (extend K M x).val :=
  congrArg Subtype.val ((fixedEquiv K M).apply_symm_apply ⟨_, g.property⟩)

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The representative for the ambient integral comes from a Levi class. -/
def point (i : M ⟶ G) (x : Space M) (A : LieClassPoints (Points K M) (extend K M x)) :
    RationalClasses (Points K M) (extend K M x) → Space G :=
  A.point (fun y => Lie.targetMapLinear i F ((fixedEquiv K M).symm y))

theorem point_eq (i : M ⟶ G) (x : Space M) (A : LieClassPoints (Points K M) (extend K M x))
    (c : RationalClasses (Points K M) (extend K M x)) :
    point K M i x A c = Lie.targetMapLinear i F (endpoint K M x (A.repr c)) := rfl

omit [LocallyOfFiniteType M.X.hom] [IsGalois F K] in
theorem target_smul (i : M ⟶ G) (m : rationalPoints M) (x : Space M) :
    Lie.targetMapLinear i F (m • x) = rationalPoints.map i m • Lie.targetMapLinear i F x := by
  change Lie.targetMapLinear i F (GroupScheme.adjoint M F (AffineWeil.sectionsCoeffEquiv F M m) x) =
    GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G (rationalPoints.map i m)) _
  rw [lieKernelHomLinear_adjoint, AffineWeil.sectionsCoeffEquiv_target]

/-- Equality in the geometric class index detects rational Levi conjugacy,
and changing the transporter in a class acts by the corresponding ambient point. -/
def ClassStatement {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] (i : M ⟶ G) (x : Space M) : Prop :=
  (∀ g h : Transporter (Points K M) (extend K M x),
    rationalClass _ _ g = rationalClass _ _ h ↔
      ∃ m : rationalPoints M, m • endpoint K M x h = endpoint K M x g) ∧
  ∀ (A B : LieClassPoints (Points K M) (extend K M x))
    (c : RationalClasses (Points K M) (extend K M x)),
    ∃ m : rationalPoints M, rationalPoints.map i m • point K M i x A c = point K M i x B c

end Langlands.Endoscopy.Weighted.GeometricLie
