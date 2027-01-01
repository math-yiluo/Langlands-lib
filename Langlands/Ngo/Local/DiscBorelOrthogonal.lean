import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability

/-! # Orthogonality of the Borel and its positive unipotent radical -/

universe u
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Matrix

namespace Langlands.Ngo.Local

/-- An adjoint invariant pairing vanishes on the Borel Lie algebra paired
with the Lie algebra of its unipotent radical over every coefficient algebra. -/
def DiscBorelOrthogonalStatement : Prop :=
  ∀ {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {n : ℕ} (C : FiniteCoordinates G n) (S : Matrix (Fin n) (Fin n) k),
    (∀ (R : Type u) [CommRing R] [Algebra k R] (g : AffinePoints G R),
      let M := ((adjointRepresentation C).affineMatrix (.of k R) g).val
      Mᵀ * S.map (algebraMap k R) * M = S.map (algebraMap k R)) →
    ∀ {A : Type u} [CommRing A] [Algebra k A] (b z : Additive (lieKernel G A)),
      b ∈ (Dynamic.parabolic p.positiveGm).lie A →
      z ∈ (Dynamic.unipotent p.positiveGm).lie A →
      C.equiv (.of k A) b ⬝ᵥ (S.map (algebraMap k A) *ᵥ C.equiv (.of k A) z) = 0

end Langlands.Ngo.Local
