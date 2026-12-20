import Langlands.Endoscopy.Weighted.GeometricWeightProof
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotient

/-! # Ordinary classes on the neutral Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois RationalLie StableOrbit LocalDuality
open Representation Multiplicative
open scoped CategoryTheory.MonObj

universe u

/-- In cocharacter coinvariants of the centralizer, rational classes in
the given group occupy exactly the torsion classes represented by coroot sums. -/
def OrdinaryKernelStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (hM : IsQuasiSplit M) (x : Space M)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp) (j : T.toGrp ⟶ M)
    (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j), IsMaximalTorus j →
    ∀ {I : Type u} (P : RootDatum I (characterLattice (baseChanged F K T))
      (cocharacterLattice (baseChanged F K T))),
    IsGeometricDatum F K T M hM.isConnectedReductive j P →
    ∀ d : TorusH1 F K T ≃* TorusClasses F K T, IsTorusClassMap F K T d →
    ∀ (A : LieClassPoints (Points K M) (extend K M x)) (δ : Coinvariants (torusAction F K T)),
      (∃ c, (d (classInvariant K M x j hj A c)).toAdd.val = δ) ↔
      δ ∈ Submodule.torsion ℤ _ ∧
        ∃ y ∈ P.corootSpan ℤ, Coinvariants.mk (torusAction F K T) y = δ

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffine M.X.left]
  [LocallyOfFiniteType M.X.hom] {x : Space M}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ M}
  {hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j}
  {A : LieClassPoints (Points K M) (extend K M x)}
  {d : TorusH1 F K T ≃* TorusClasses F K T}

/-- The ordinary class in the full coinvariants. -/
def ordinaryClass (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (x : Space M) (j : T.toGrp ⟶ M)
    (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)
    (A : LieClassPoints (Points K M) (extend K M x))
    (d : TorusH1 F K T ≃* TorusClasses F K T)
    (c : RationalClasses (Points K M) (extend K M x)) : Coinvariants (torusAction F K T) :=
  (d (classInvariant K M x j hj A c)).toAdd.val

theorem ordinaryClass_injective [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    Function.Injective (ordinaryClass K M x j hj A d) := by
  intro a b h
  exact ((weight (K := K) M x T j hj).1 A A a b).mp
    (d.injective (Multiplicative.toAdd.injective (Subtype.ext h)))

/-- The Lie class weight can be read directly on any cocharacter lift. -/
theorem classWeight_of_lift (κ : fixedDual (torusAction F K T))
    (c : RationalClasses (Points K M) (extend K M x)) (y : cocharacterLattice (baseChanged F K T))
    (hy : Coinvariants.mk (torusAction F K T) y = ordinaryClass K M x j hj A d c) :
    classWeight K M x j hj A d κ c = (κ.val (ofAdd y) : ℂ) := by
  change (onCoinvariants (torusAction F K T) κ (ofAdd (ordinaryClass K M x j hj A d c)) : ℂ) = _
  rw [← hy]
  rfl

end Langlands.Endoscopy.Weighted.GeometricLie
