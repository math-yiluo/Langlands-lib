import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # Statement: a torus conjugate on separably closed points to the pinned torus is maximal -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- Over a separable closure `K` of `F`, let `d` be pinning data of a connected reductive `G`,
`i : T → G` a homomorphism of group schemes over `F` and `e : T̄_K ≅ T_K` an isomorphism from the
pinned torus with `IsConjugatingIso d i h e`: on `K`-points, `i_K ∘ e` is the conjugate by
`h ∈ G(K)` of the inclusion of the pinned torus. Then `i` is a maximal torus of `G`. -/
def ConjugatingIsoMaximalTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (d : GaloisPinningData F K G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (i : T.toGrp ⟶ G) (h : affinePoints G (CommAlgCat.of F K))
      (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T),
      IsConjugatingIso d i h e → IsMaximalTorus i

end Langlands.Endoscopy.TransferFactor
