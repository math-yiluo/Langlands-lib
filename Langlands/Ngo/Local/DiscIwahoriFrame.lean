import Langlands.Ngo.Local.DiscBorelDerivative
import Langlands.GroupScheme.ElementaryOrbitLimit
import Mathlib.FieldTheory.IsSepClosed

/-! # A uniform Borel frame for coefficient derivatives -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1400000 in
/-- Choose one Borel factorization for all coefficient derivatives. The
integral factor has Iwahori logarithmic derivative and the Borel term has
integral toral projection. -/
def DiscIwahoriFrameStatement : Prop :=
  ∀ {k K F : Type u} [Field k] [Field K] [IsSepClosed K] [Field F] [Algebra k K]
    [Algebra k F] [Algebra (PowerSeries K) F] [IsScalarTower k (PowerSeries K) F]
    [IsFractionRing (PowerSeries K) F]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (j : AffinePoints G F),
    let i := IsScalarTower.toAlgHom k (PowerSeries K) F
    let r : PowerSeries K →ₐ[k] K := OrbitLimit.constantCoeffAlg
    ∃ (b : AffinePoints G F) (u : AffinePoints G (PowerSeries K)),
      b ∈ (Dynamic.parabolic p.positiveGm).carrier _ ∧ j = b * affineMap G i u ∧
      (∃ (n : normalizerPoints p.inclusion) (y : AffinePoints G K),
        y ∈ (Dynamic.parabolic p.positiveGm).carrier _ ∧
        affineMap G r u = G.constantPoint n.val _ * y) ∧
      ∀ (d : K →ₐ[k] DualNumber K), (∀ a, (d a).fst = a) →
      ∃ (dO : PowerSeries K →ₐ[k] DualNumber (PowerSeries K)) (dF : F →ₐ[k] DualNumber F)
        (v : Additive (lieKernel G F)) (w : Additive (lieKernel G (PowerSeries K))),
        (∀ a, (dO a).fst = a) ∧ (∀ a, (dF a).fst = a) ∧
        (∀ a n, PowerSeries.coeff n (dO a).snd = (d (PowerSeries.coeff n a)).snd) ∧
        (∀ a, dF (i a) = GeneralLinear.DualNumber.coefficientAlgMap
          (R := CommRingCat.of k) i (dO a)) ∧
        affineMap G dF j = Lie.constant G j * v.toMul.val ∧
        affineMap G dO u = Lie.constant G u * w.toMul.val ∧
        lieKernelMapLinear G r w ∈ (Dynamic.parabolic p.positiveGm).lie K ∧
        let z := adjoint G F (affineMap G i u) (v - lieKernelMapLinear G i w)
        z ∈ (Dynamic.parabolic p.positiveGm).lie F ∧
        ∃ t : lieKernel p.torus.toGrp (PowerSeries K),
          z - toralVector p (lieKernelMap p.torus.toGrp i t) ∈
            (Dynamic.unipotent p.positiveGm).lie F

end Langlands.Ngo.Local
