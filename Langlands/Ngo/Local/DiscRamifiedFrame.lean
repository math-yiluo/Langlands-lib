import Langlands.Ngo.Local.DiscIwahoriFrame

/-! # Differentiating a moving frame after ramification -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1800000 in
/-- A single integral frame on a ramified disc normalizes all logarithmic
 derivatives of a moving frame over the original punctured disc, even after
 left multiplication by a frame defined over the constant ramified field. -/
def DiscRamifiedFrameStatement : Prop :=
  ∀ {k K L R F E : Type u} [Field k] [Field K] [Field L] [IsSepClosed L]
    [Field R] [Field F] [Field E] [Algebra k K] [Algebra k L]
    [Algebra k R] [Algebra k F] [Algebra k E]
    [Algebra (PowerSeries K) R] [IsScalarTower k (PowerSeries K) R]
    [IsFractionRing (PowerSeries K) R]
    [Algebra (PowerSeries L) F] [IsScalarTower k (PowerSeries L) F]
    [IsFractionRing (PowerSeries L) F]
    [Algebra (PowerSeries L) E] [IsScalarTower k (PowerSeries L) E]
    [IsFractionRing (PowerSeries L) E]
    (f : K →ₐ[k] L) (τ : PowerSeries K) (φ : PowerSeries L →ₐ[k] PowerSeries L),
    PowerSeries.constantCoeff τ = 0 → (∀ c, φ (PowerSeries.C c) = PowerSeries.C c) →
    φ PowerSeries.X = PowerSeries.mapAlgHom f τ →
    let i := IsScalarTower.toAlgHom k (PowerSeries L) F
    let j := IsScalarTower.toAlgHom k (PowerSeries L) E
    let r := IsScalarTower.toAlgHom k (PowerSeries K) R
    let π : PowerSeries L →ₐ[k] L := OrbitLimit.constantCoeffAlg
    ∀ (g : F →ₐ[k] E) (e : R →ₐ[k] E),
      (∀ b, g (i b) = j (φ b)) → (∀ a, e (r a) = j (PowerSeries.mapAlgHom f a)) →
      ∀ {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
        (p : SplitPinning G) (a : AffinePoints G R) (x : AffinePoints G F),
        let P := Dynamic.parabolic p.positiveGm
        ∃ (q : AffinePoints G E) (u : AffinePoints G (PowerSeries L)),
          q ∈ P.carrier _ ∧ affineMap G j u = q * (affineMap G e a * affineMap G g x) ∧
          ∀ (d : L →ₐ[k] DualNumber L) (D : PowerSeries L →ₐ[k] DualNumber (PowerSeries L))
            (dF : F →ₐ[k] DualNumber F) (v : Additive (lieKernel G F)),
            (∀ b, (d b).fst = b) → (∀ b, (D b).fst = b) → (∀ b, (d (f b)).snd = 0) →
            (∀ b n, PowerSeries.coeff n (D b).snd = (d (PowerSeries.coeff n b)).snd) →
            (∀ b, dF (i b) = GeneralLinear.DualNumber.coefficientAlgMap
              (R := CommRingCat.of k) i (D b)) →
            affineMap G dF x = Lie.constant G x * v.toMul.val →
            ∃ w : Additive (lieKernel G (PowerSeries L)),
              affineMap G D u = Lie.constant G u * w.toMul.val ∧
              lieKernelMapLinear G π w ∈ P.lie L ∧
              ∃ t : lieKernel p.torus.toGrp (PowerSeries L),
                adjoint G E (affineMap G j u) (lieKernelMapLinear G g v - lieKernelMapLinear G j w) -
                  toralVector p (lieKernelMap p.torus.toGrp j t) ∈ (Dynamic.unipotent p.positiveGm).lie E

end Langlands.Ngo.Local
