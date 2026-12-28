import Langlands.Stabilization.Local.Weighted.Expansions.InnerOrbit
import Langlands.Stabilization.Local.Weighted.Expansions.StableFibre
import Langlands.GroupScheme.AutomorphicActionPointIso
import Langlands.GroupScheme.Rational.SplitTorusVectorCocycle

/-! # Stable orbital sums in an inner chart -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration MeasureTheory
open scoped _root_.CategoryTheory.MonObj PadicField.CanonicalLocalField

universe u

/-- Comparison with the quotient measures transported separately for each orbit. -/
def MatchedOrbitSum {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] {I : Type u} [Fintype I]
    (θ : G ≃* G) (i : G →* H) (j : G → H) (r : I → G) : Prop :=
  let B := TwistedSpace.ofAut θ
  let C := TwistedSpace.ofAut (MulEquiv.refl H)
  letI : ∀ t, MeasurableSpace (LeftQuotient (B.centralizer (r t))) := fun _ => borel _
  letI : ∀ t, MeasurableSpace (LeftQuotient (C.centralizer (j (r t)))) := fun _ => borel _
  ∃ e : ∀ t, LeftQuotient (B.centralizer (r t)) ≃ᵐ LeftQuotient (C.centralizer (j (r t))),
    (∀ t g, e t (leftQuotientMap _ g) = leftQuotientMap _ (i g)) ∧
    ∀ (ν : ∀ t, Measure (LeftQuotient (B.centralizer (r t)))) (f : H → ℂ),
      (∑ t, B.orbitalIntegral (r t) (ν t) (f ∘ j)) =
        ∑ t, C.orbitalIntegral (j (r t)) ((ν t).map (e t)) f

set_option maxHeartbeats 3500000 in
/-- A regular stable transversal for the twist gives an ambient transversal
with the same stable orbital sum for matching quotient measures. -/
def StableOrbitStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {G A H D : GroupScheme (Spec (CommRingCat.of F.Carrier))}
    (m : G ⟶ A) (hm : IsAdjointQuotient m) (i : G ⟶ H) (q : H ⟶ D)
    (j : G.X ⟶ H.X), IsQuasiSplit H → IsTorus D → IsClosedSubgroup i →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    let S := CommRingCat.of F.Carrier
    let L := CommAlgCat.of S F.Carrier
    let R := (algSpec S).obj (.op L)
    letI : TopologicalSpace L := F.canonicalTopologicalData.topology
    letI := G.affinePointsTopologicalSpace L
    letI := H.affinePointsTopologicalSpace L
    ∀ (a : R ⟶ A.X) (d : R ⟶ D.X) (hR : IsTerminal R),
    IsPullback j (hR.from G.X) q.hom.hom d →
    (∀ (T : Over (Spec S)) (g x y : T ⟶ G.X),
      (g * x * hm.innerAction.act (hR.from T ≫ a) y) ≫ j =
        (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)) →
    (∀ u : R ⟶ D.X, ∃ (z : R ⟶ H.X) (n : ℤ),
      z ∈ (GroupScheme.center H).carrier R ∧ u = (z ≫ q.hom.hom) * d ^ n) →
    let e := GroupScheme.Lie.affineSelfTestIso S
    let θ := hm.innerAction.basePointIso (e.inv ≫ a)
    ∀ (x : Regular θ) (T : StableRepresentatives θ x),
    let s : ↥T.reps → rationalPoints H := fun t => t.val.val ≫ j
    (∀ t, geometricConjugate (Iso.refl H) (x.val ≫ j) (s t)) ∧
    (∀ h : rationalPoints H, geometricConjugate (Iso.refl H) (x.val ≫ j) h →
      ∃ t, (rationalTwist (Iso.refl H)).IsConjugate ⊤ (s t) h) ∧
    (∀ t u, (rationalTwist (Iso.refl H)).IsConjugate ⊤ (s t) (s u) → t = u) ∧
    MatchedOrbitSum (hm.innerAction.pointAut R a) (G.affinePointsTarget i L)
      (fun g => g ≫ j) (fun t : ↥T.reps => e.hom ≫ t.val.val)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.StableOrbitStatement
