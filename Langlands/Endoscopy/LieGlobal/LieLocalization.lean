import Langlands.Endoscopy.LieGlobal.JointDescent
import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.Stabilization.TwistedElliptic.AdelicCohomology

/-! # Rational images in adelic Lie and group orbits -/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global GroupScheme Stabilization.Elliptic Stabilization.TwistedElliptic

universe u

section

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

local notation "K" => AlgebraicClosure k
local notation "B" => GeomAdeles k

/-- The two stabilizer tests and the common Galois conjugators used to
compare rational and adelic orbits. -/
def StableLiePair (X : Additive (lieKernel G K)) (t : Lie.AffinePoints G K) : Prop :=
  SameStabilizer X t ∧
  SameStabilizer (lieKernelMapLinear G (Algebra.TensorProduct.includeLeft : K →ₐ[k] B) X)
    (Adelic.diagonal G t) ∧
  ∀ σ : K ≃ₐ[k] K, ∃ h : Lie.AffinePoints G K,
    lieKernelMapLinear G σ.toAlgHom X = adjoint G K h X ∧
    Lie.affineMap G σ.toAlgHom t = h * t * h⁻¹

/-- A single conjugator over the geometric adeles taking `X` to `Y`. -/
def CarriesToAdelicLie (X : Additive (lieKernel G K)) (Y : Additive (lieKernel G (Adeles k)))
    (g : Lie.AffinePoints G B) : Prop :=
  adjoint G B g (lieKernelMapLinear G Algebra.TensorProduct.includeLeft X) =
    lieKernelMapLinear G Algebra.TensorProduct.includeRight Y

/-- The adelic orbit of `Y` contains a rational vector with geometric orbit `X`. -/
def InLieLocalization (X : Additive (lieKernel G K)) (Y : Additive (lieKernel G (Adeles k))) :
    Prop :=
  ∃ (Z : Additive (lieKernel G k)) (h : Lie.AffinePoints G K) (u : AdelicGroupPoints k G),
    adjoint G K h X = lieKernelMapLinear G (Algebra.ofId k K) Z ∧
    adjoint G (Adeles k) u (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) Z) = Y

end

/-- Every transported adelic Lie vector has a unique corresponding adelic
point, with the same transporters and the same rational image test. -/
def LieLocalizationStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (X : Additive (lieKernel G (AlgebraicClosure k)))
    (t : Lie.AffinePoints G (AlgebraicClosure k)), StableLiePair X t →
    ∀ (Y : Additive (lieKernel G (Adeles k))), (∃ g, CarriesToAdelicLie X Y g) →
    ∃! y : AdelicGroupPoints k G,
      (∀ g, CarriesToAdelicLie X Y g ↔
        g * Adelic.diagonal G t * g⁻¹ = Adelic.extend G y) ∧
      ∃ hy : fromAdeles k G (ConjClasses.mk y) = fromClosure k G (ConjClasses.mk t),
        InLieLocalization X Y ↔
          ⟨ConjClasses.mk y, hy⟩ ∈ Set.range (localize k G (ConjClasses.mk t))

end Langlands.Endoscopy.LieGlobal
