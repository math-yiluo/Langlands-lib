import Langlands.Geometry.FormalGroup.DieudonneCovectorGroupScheme
import Langlands.Geometry.FormalGroup.FiniteDieudonneStatement

/-! # Affine reconstruction from primitive covectors -/

noncomputable section

universe u

namespace Langlands.DieudonneCovectors

open GroupScheme.AffineCoordinates

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
attribute [local instance] coordinateCharP

section Evaluation

variable (T : FinitePGroupScheme p k)

local notation "A" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "M" => ofGroupScheme p k (FinitePGroupScheme.G T)

variable {B : Type u} [CommRing B] [Algebra k B] [CharP B p]

/-- Evaluate every primitive covector on the specified algebra point. -/
def pointEvaluation (a : A →ₐ[k] B) : M →ₗ[WittVector p k] WittCovector.Full p B :=
  (WittCovector.Full.map a).comp (primitives p k A).subtype

@[simp]
theorem pointEvaluation_apply (a : A →ₐ[k] B) (x : M) :
    pointEvaluation p k T a x = WittCovector.Full.map a x.val := rfl

theorem pointEvaluation_frobenius (a : A →ₐ[k] B) (x : M) :
    pointEvaluation p k T a (frobenius p k A x) =
      WittCovector.Full.frobenius (k := k) (pointEvaluation p k T a x) :=
  WittCovector.Full.map_frobenius a x.val

theorem pointEvaluation_verschiebung (a : A →ₐ[k] B) (x : M) :
    pointEvaluation p k T a (verschiebung p k A x) =
      WittCovector.Full.verschiebung (k := k) (pointEvaluation p k T a x) :=
  WittCovector.Full.map_verschiebung a x.val

end Evaluation

/-- Every Witt-linear intertwiner to the covectors of an affine test
algebra is evaluation at a unique point of the given finite group. -/
def HasAffinePointReconstruction (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] [PerfectRing k p] (T : FinitePGroupScheme p k) : Prop :=
  let A := hopfAlgebra T.G.toGrp
  let M := ofGroupScheme p k T.G
  ∀ (B : Type u) [CommRing B] [Algebra k B] [CharP B p]
    (g : M →ₗ[WittVector p k] WittCovector.Full p B),
    (∀ x : M, g (frobenius p k A x) = WittCovector.Full.frobenius (k := k) (g x)) →
    (∀ x : M, g (verschiebung p k A x) = WittCovector.Full.verschiebung (k := k) (g x)) →
    ∃! a : A →ₐ[k] B, ∀ x : M, WittCovector.Full.map a x.val = g x

/-- Affine reconstruction of finite commutative groups of p-power exponent
over a perfect field from their primitive covector modules. -/
def PrimitiveAffinePointReconstructionStatement (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] [PerfectRing k p] : Prop :=
  ∀ T : FinitePGroupScheme p k, HasAffinePointReconstruction p k T

end Langlands.DieudonneCovectors
