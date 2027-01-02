import Langlands.Endoscopy.LieGlobal.JointDescent
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.LocalGroupIso

/-! # Strongly regular companions on a prescribed torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme

universe u

section

variable {k : Type u} [Field k]
  {H G : GroupScheme (Spec (CommRingCat.of k))} {U : Over (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A]

/-- The differential of a local group isomorphism at a test, expressed on
actual dual-number points. -/
def TransportsLieAtTest (e : LocalGroupIso H G U)
    (a : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ U)
    (X : Additive (lieKernel H A)) (Y : Additive (lieKernel G A)) : Prop :=
  let i := TrivSqZeroExt.inlAlgHom k A A
  Y.toMul.val = e.toFun ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom i).op ≫ a)
    X.toMul.val

end

/-- A rational Lie vector with maximal torus centralizer admits a rational
group point with that centralizer. Their images under any local group
isomorphism have equal stabilizers. -/
def LieCompanionStatement : Prop :=
  ∀ {k : Type u} [Field k] [Infinite k] {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom],
    IsConnectedReductive H →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ H),
    IsMaximalTorus i → ∀ X : Additive (lieKernel H k),
    (Lie.elementCentralizer H X.toMul).IsRepresentedBy i →
    ∃ t : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ H.X,
      (H.pointCentralizer t).IsRepresentedBy i ∧
      ∀ {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
        {U : Over (Spec (CommRingCat.of k))} (e : LocalGroupIso H G U)
        {A : Type u} [CommRing A] [Algebra k A]
        (a : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ U),
        let W := lieKernelMapLinear H (Algebra.ofId k A) X
        (∃! Y, TransportsLieAtTest e a W Y) ∧
        ∀ Y, TransportsLieAtTest e a W Y → SameStabilizer Y (e.toFun a (toUnit _ ≫ t))

end Langlands.Endoscopy.LieGlobal
