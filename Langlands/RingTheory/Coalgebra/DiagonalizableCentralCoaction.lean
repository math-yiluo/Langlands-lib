import Langlands.RingTheory.Coalgebra.GroupAlgebraComodule
import Langlands.GroupScheme.AffineHopfCoordinates
import Langlands.GroupScheme.Torus.DiagonalizableHopf
import Langlands.GroupScheme.HopfSpecCentrality
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.Torus.DiagonalizableSourceCoordinates

/-! # The coordinate map of a central diagonalizable subgroup is a central coaction

For an affine group scheme `G` over `Spec R` and a homomorphism `f : D(M) → G` from the
diagonalizable group of an additive commutative group `M`, the coordinate map
`O(G) → R[M]` corresponding to `f` (through the chosen Hopf coordinates of `G` and the standard
Hopf algebra of `D(M)`) is a bialgebra homomorphism; when `f` is central it is central in the
sense of `Langlands.RingTheory.GroupAlgebraComodule.IsCentral`. -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.AffineCoordinates

variable {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M] {G : GroupScheme (Spec R)}
  [IsAffine G.X.left]

/-- The Hopf algebra map `O(G) → R[M]` whose relative spectrum is `f : D(M) → G`, through the
chosen Hopf coordinates `AffineCoordinates.hopfSpecIso G` and the identification
`Diagonalizable.hopfSpecIso R M` of `D(M)` with the spectrum of `R[M]`. -/
def diagonalizablePullback (f : (Diagonalizable.groupScheme R M).toGrp ⟶ G) :
    hopfAlgebra G ⟶ Diagonalizable.hopfAlgebra R M :=
  CompleteLocalDeformation.diagonalSourceCoordinateMap f

/-- The relative spectrum of `diagonalizablePullback f` is `f` up to the coordinate
isomorphisms. -/
theorem hopfSpec_map_diagonalizablePullback (f : (Diagonalizable.groupScheme R M).toGrp ⟶ G) :
    (hopfSpec R).map (diagonalizablePullback f).op =
      (Diagonalizable.hopfSpecIso R M).hom ≫ f ≫ (hopfSpecIso G).inv :=
  CompleteLocalDeformation.diagonalSourceCoordinateMap_spec f

/-- If `f : D(M) → G` is central, the coordinate map `O(G) → R[M]` is a central bialgebra
homomorphism: the coactions `(r ⊗ id) ∘ Δ` and `(id ⊗ r) ∘ Δ` agree after the swap. -/
theorem isCentral_diagonalizablePullback {f : (Diagonalizable.groupScheme R M).toGrp ⟶ G}
    (hf : IsCentral f) :
    Langlands.RingTheory.GroupAlgebraComodule.IsCentral (diagonalizablePullback f).hom := by
  have hc : IsCentral ((hopfSpec R).map (diagonalizablePullback f).op) := by
    rw [hopfSpec_map_diagonalizablePullback, ← Category.assoc]
    exact (hf.comp (Diagonalizable.hopfSpecIso R M).hom).comp_iso (hopfSpecIso G).symm
  have h := (HopfSpecCentrality.isCentral_iff_rTensor_comul_eq _).mp hc
  exact LinearMap.ext fun a => (h a).symm

end Langlands.GroupScheme.AffineCoordinates
