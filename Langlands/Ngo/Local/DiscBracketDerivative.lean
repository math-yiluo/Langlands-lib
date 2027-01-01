import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # Integral brackets from a moving frame -/

universe u
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

/-- When the framed Lie vector is constant to first order, the bracket with
the left logarithmic derivative is the coefficient derivative. It reduces
into the unipotent Lie algebra if the original reduction is constant to
first order modulo this Lie algebra. -/
def DiscBracketDerivativeStatement : Prop :=
  ∀ {k A E L : Type u} [Field k] [CommRing A] [Field E] [Field L]
    [Algebra k A] [Algebra k E] [Algebra k L]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {n : ℕ} (C : FiniteCoordinates G n)
    (i : A →ₐ[k] E) (r : A →ₐ[k] L)
    (dA : A →ₐ[k] DualNumber A) (dE : E →ₐ[k] DualNumber E) (dL : L →ₐ[k] DualNumber L),
    (∀ a, (dA a).fst = a) → (∀ b, (dE b).fst = b) → (∀ c, (dL c).fst = c) →
    (∀ a, dE (i a) = GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) i (dA a)) →
    (∀ a, dL (r a) = GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) r (dA a)) →
    ∀ (Y : Additive (lieKernel G A)) (j : AffinePoints G E)
      (v : Additive (lieKernel G E)) (a : Additive (lieKernel G L)),
      let Z := lieKernelMapLinear G i Y
      let U := Dynamic.unipotent p.positiveGm
      affineMap G dE j = Lie.constant G j * v.toMul.val →
      (∀ l, (dE (C.equiv (.of k E) (adjoint G E j Z) l)).snd = 0) →
      lieKernelMapLinear G r Y - a ∈ U.lie L →
      (∀ l, (dL (C.equiv (.of k L) a l)).snd = 0) →
      ∃ w : Additive (lieKernel G A),
        (∀ l, C.equiv (.of k A) w l = (dA (C.equiv (.of k A) Y l)).snd) ∧
        ⁅Z,v⁆ = lieKernelMapLinear G i w ∧ lieKernelMapLinear G r w ∈ U.lie L

end Langlands.Ngo.Local
