import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # Isotropy for directions in a common Borel frame -/

universe u
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Matrix Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1600000 in
/-- A pairing of two directions via the adjoint differential comes from
an element with zero reduction, given Iwahori corrections in a common frame
and integral brackets reducing into the positive unipotent Lie algebra. -/
def DiscFlagIsotropyStatement : Prop :=
  ∀ {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {n : ℕ} (C : FiniteCoordinates G n) (S : Matrix (Fin n) (Fin n) k),
    Sᵀ = S →
    (∀ (R : Type u) [CommRing R] [Algebra k R],
      let B := S.map (algebraMap k R)
      (∀ g : AffinePoints G R,
        let M := ((adjointRepresentation C).affineMatrix (.of k R) g).val
        Mᵀ * B * M = B) ∧
      ∀ Z : lieKernel G R,
        let D := (adjointRepresentation C).tangentMatrix R Z
        Dᵀ * B = -(B * D)) →
    ∀ {A E L : Type u} [CommRing A] [CommRing E] [CommRing L]
      [Algebra k A] [Algebra k E] [Algebra k L] (i : A →ₐ[k] E) (r : A →ₐ[k] L)
      (Y : Additive (lieKernel G A)) (a : AffinePoints G E),
      let P := Dynamic.parabolic p.positiveGm
      let U := Dynamic.unipotent p.positiveGm
      let Z := lieKernelMapLinear G i Y
      let V := fun x : Additive (lieKernel G E) =>
        (∃ v : Additive (lieKernel G A), lieKernelMapLinear G r v ∈ P.lie L ∧
          adjoint G E a (x - lieKernelMapLinear G i v) ∈ P.lie E) ∧
        (∃ w : Additive (lieKernel G A), lieKernelMapLinear G r w ∈ U.lie L ∧
          ⁅Z, x⁆ = lieKernelMapLinear G i w)
      lieKernelMapLinear G r Y ∈ P.lie L → adjoint G E a Z ∈ P.lie E →
      ∀ x y, V x → V y →
        ∃ c : A, r c = 0 ∧ i c = C.equiv (.of k E) x ⬝ᵥ (S.map (algebraMap k E) *ᵥ
          ((adjointRepresentation C).tangentMatrix E Z.toMul *ᵥ C.equiv (.of k E) y))

end Langlands.Ngo.Local
