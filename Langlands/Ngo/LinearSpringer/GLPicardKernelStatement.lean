import Langlands.Ngo.LinearSpringer.SpectralOrder
import Langlands.GroupScheme.FiniteFreeAlgebraUnitsQuotient
import Langlands.GroupScheme.Loop.PicardKernel

/-! # The kernel of `J → J♭` on local Picard groups has dimension `δ` -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.LinearSpringer

/-- Let `K` be algebraically closed, `P` a monic polynomial of positive degree over `K[[t]]`
with separable generic fibre, `B` its spectral order and `B♭` the normalization, with finite
bases `b`, `b'` over `K[[t]]`. Let `J = R_{B/K[[t]]} 𝔾_m`, `J♭ = R_{B♭/K[[t]]} 𝔾_m` and
`J → J♭` the homomorphism induced by `B → B♭`. For every commutative group law `L` on framed
`J`-torsor classes over the disc and every map `p` of framed torsor classes compatible with
`J → J♭` on loops, the kernel of `p` is represented by a commutative affine group scheme of
finite type over `K` whose dimension is Serre's invariant `δ`. -/
def GLPicardKernelStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (P : Polynomial (PowerSeries K)) (hP : P.Monic),
    0 < P.natDegree → (genericPolynomial P).Separable →
    ∀ {n m : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of (PowerSeries K)) (B P))
      (b' : Module.Basis (Fin m) (CommRingCat.of (PowerSeries K)) (normalization P))
      [Smooth (FiniteFreeAlgebraUnits.groupScheme b).X.hom]
      [Smooth (FiniteFreeAlgebraUnits.groupScheme b').X.hom]
      (L : PicardLaw (k := CommRingCat.of K) (FiniteFreeAlgebraUnits.groupScheme b))
      (p : grassmannian (k := CommRingCat.of K) (FiniteFreeAlgebraUnits.groupScheme b) ⟶
        grassmannian (k := CommRingCat.of K) (FiniteFreeAlgebraUnits.groupScheme b')),
      IsLoopMap (FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)) p →
      ∃ Q : GroupScheme (Spec (CommRingCat.of K)),
        IsCommMonObj Q.X ∧ IsAffineHom Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧
        Nonempty (KernelPresentation L p Q) ∧
        topologicalKrullDim Q.X.left = (((delta P hP : ℕ) : ℕ∞) : WithBot ℕ∞)

end Langlands.Ngo.LinearSpringer
