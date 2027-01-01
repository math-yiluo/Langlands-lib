import Langlands.Ngo.Local.DiscBracketDerivative
import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralDilation
import Langlands.GroupScheme.ElementaryOrbitLimit

/-! # Coefficient derivatives of a fixed affine flag -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1600000 in
/-- For an integral Lie vector in Iwahori position conjugate to a constant
family, every coefficient derivative of the frame gives an integral bracket
with unipotent reduction. The characteristic map value descends to the disc. -/
def DiscFlagDerivativeStatement : Prop :=
  ∀ {k K L F : Type u} [Field k] [Field K] [IsAlgClosed K] [Field L] [Field F]
    [Algebra k K] [Algebra k L] [Algebra k F] (f : K →ₐ[k] L) (i : PowerSeries L →ₐ[k] F),
    Function.Injective i →
    ∀ {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
      (p : SplitPinning G) (χ : vectorScheme G ⟶ toralBase k p.rootDatum),
      IsCharacteristicMap p χ →
      ∀ {n : ℕ} (C : FiniteCoordinates G n)
        (X : Additive (lieKernel G (PowerSeries K)))
        (a : toralInvariants k p.rootDatum →ₐ[k] PowerSeries K),
        vectorPoints G (PowerSeries K) X ≫ χ = toralBasePoints k p.rootDatum _ a →
        let r : PowerSeries L →ₐ[k] L := OrbitLimit.constantCoeffAlg
        let m := PowerSeries.mapAlgHom f
        ∀ (Y : Additive (lieKernel G (PowerSeries L))) (j : AffinePoints G F),
          lieKernelMapLinear G r Y ∈ (Dynamic.parabolic p.positiveGm).lie L →
          adjoint G F j (lieKernelMapLinear G i Y) = lieKernelMapLinear G (i.comp m) X →
          vectorPoints G (PowerSeries L) Y ≫ χ = toralBasePoints k p.rootDatum _ (m.comp a) ∧
          ∀ (d : L →ₐ[k] DualNumber L) (dO : PowerSeries L →ₐ[k] DualNumber (PowerSeries L))
            (dF : F →ₐ[k] DualNumber F) (v : Additive (lieKernel G F)),
            (∀ b, (d b).fst = b) → (∀ c, (dO c).fst = c) → (∀ z, (dF z).fst = z) →
            (∀ b, (d (f b)).snd = 0) →
            (∀ c l, PowerSeries.coeff l (dO c).snd = (d (PowerSeries.coeff l c)).snd) →
            (∀ c, dF (i c) = GeneralLinear.DualNumber.coefficientAlgMap
              (R := CommRingCat.of k) i (dO c)) →
            affineMap G dF j = Lie.constant G j * v.toMul.val →
            ∃ w : Additive (lieKernel G (PowerSeries L)),
              (∀ l, C.equiv (.of k (PowerSeries L)) w l =
                (dO (C.equiv (.of k (PowerSeries L)) Y l)).snd) ∧
              ⁅lieKernelMapLinear G i Y,v⁆ = lieKernelMapLinear G i w ∧
              lieKernelMapLinear G r w ∈ (Dynamic.unipotent p.positiveGm).lie L

end Langlands.Ngo.Local
