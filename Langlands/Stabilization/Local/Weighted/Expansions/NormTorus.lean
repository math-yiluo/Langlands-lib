import Langlands.GroupScheme.Torus.SplitPointTopology
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.LocalField.PadicBridge

/-! # A torus morphism realizing a power subgroup -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open CategoryTheory AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj

universe u

/-- The torus construction in III.2.2 (3) over the p-adic splitting field,
with the actual image on rational points and the geometric kernel. -/
def NormTorusStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {I : Type} [Fintype I]
    (N : ℕ) [NeZero N] (V : Subgroup (I → F.Carrierˣ)),
    (powMonoidHom N).range ≤ V →
    let K := CommRingCat.of F.Carrier
    let R := CommAlgCat.of K F.Carrier
    let Ω := CommRingCat.of (AlgebraicClosure F.Carrier)
    let b := Spec.map (CommRingCat.ofHom (algebraMap F.Carrier (AlgebraicClosure F.Carrier)))
    ∃ (G : GroupScheme (Spec K)) (π : G ⟶ splitTorus.laurentGroupScheme (ULift.{u} I) K),
      IsTorus G ∧ IsTorus (GroupScheme.kernel π) ∧
      ConnectedSpace (((GroupScheme.baseChange b).obj (GroupScheme.kernel π)).X.left) ∧
      (∀ t : I → F.Carrierˣ, t ∈ V ↔ ∃ x : G.affinePoints R, ∀ l : I,
        splitTorus.laurentAffinePointsEquiv (ULift.{u} I) K R (x ≫ π.hom.hom) (ULift.up l) = t l) ∧
      ∀ U : Over (Spec Ω), Function.Surjective
        (fun x : U ⟶ ((GroupScheme.baseChange b).obj G).X =>
          x ≫ ((GroupScheme.baseChange b).map π).hom.hom)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.NormTorusStatement
