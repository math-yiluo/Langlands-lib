import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.Absolute.Borel
import Langlands.GroupScheme.Reductive.Basic

/-! # Zariski closedness of quasi-semisimple twisted conjugacy classes

Over an algebraically closed field `k` of characteristic zero, let `G` be a connected reductive
group, `θ` an automorphism of `G` some positive power of which is inner, and `p ∈ G(k)` such that
`Int(p) ∘ θ` preserves a Borel pair (`p θ` is semisimple in the sense of Mœglin–Waldspurger,
vol. 1, I.1.3). Then the twisted conjugacy class `{g⁻¹ p θ(g) | g ∈ G(k)}` is Zariski closed:
the twisted form of Springer–Steinberg, *Conjugacy classes*, II.3.6 and II.3.8.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme

universe u

/-- Over an algebraically closed field `k` of characteristic zero, for a connected reductive `G`,
an automorphism `θ` with an inner positive power and a point `p` such that `Int(p) ∘ θ`
(`adjointAt θ p`) preserves a Borel pair, the twisted class `{g⁻¹ p θ(g) | g ∈ G(k)}` is the set of
`k`-points lying in a closed subset of the underlying space of `G`. -/
def TwistedClassZariskiClosedStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ θ : G ≅ G,
    (∃ n : ℕ, 0 < n ∧ ∃ t : rationalPoints G,
      (fun e : G ≅ G => e ≪≫ θ)^[n] (Iso.refl _) = G.innerIso t) →
    ∀ p : rationalPoints G,
    (∃ (B : GroupScheme (Spec (CommRingCat.of k)))
      (T : CommGroupScheme (Spec (CommRingCat.of k)))
      (i : B ⟶ G) (j : T.toGrp ⟶ G), IsBorelPair i j ∧
        ∃ (e : B ≅ B) (d : T.toGrp ≅ T.toGrp),
          i ≫ (adjointAt θ p).hom = e.hom ≫ i ∧ j ≫ (adjointAt θ p).hom = d.hom ≫ j) →
    ∃ Z : Set G.X.left, IsClosed Z ∧ ∀ y : rationalPoints G,
      y.left (IsLocalRing.closedPoint k) ∈ Z ↔ ∃ g, y = (rationalTwist θ).conj g p

end Langlands.Endoscopy.SimultaneousTransfer
