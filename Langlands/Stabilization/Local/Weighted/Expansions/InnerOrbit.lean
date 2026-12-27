import Langlands.Stabilization.Local.Weighted.Expansions.InnerUntwisting
import Langlands.GroupScheme.AffinePointTopology
import Langlands.Endoscopy.TwistedSpace

/-! # Restricting orbital integrals in the untwisting chart -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open Endoscopy QuotientIntegration MeasureTheory Topology
open scoped _root_.CategoryTheory.MonObj PadicField.CanonicalLocalField

universe u

/-- The quotient comparison uses Borel measures on the left coset spaces.
`Z` specifies the rational points of the scheme centre. -/
def InnerOrbitComparison {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (θ : G ≃* G) (i : G →* H)
    (j : G → H) (Z : Subgroup H) : Prop :=
  let B := TwistedSpace.ofAut θ
  let C := TwistedSpace.ofAut (MulEquiv.refl H)
  IsClosedEmbedding j ∧
  (∀ f : H → ℂ, IsLocallyConstant f → HasCompactSupport f →
    IsLocallyConstant (f ∘ j) ∧ HasCompactSupport (f ∘ j)) ∧
  ∀ x : G,
    (∀ h : H, ∃ (n : ℤ) (z : H) (g : G), z ∈ Z ∧ h = j x ^ n * z * i g) ∧
    (∀ h : H, h ∈ C.centralizer (j x) ↔ ∃ (n : ℤ) (z : H) (g : G),
      z ∈ Z ∧ g ∈ B.centralizer x ∧ h = j x ^ n * z * i g) ∧
    (∀ y : G, B.IsConjugate ⊤ x y ↔ C.IsConjugate ⊤ (j x) (j y)) ∧
    letI := borel (LeftQuotient (B.centralizer x))
    letI := borel (LeftQuotient (C.centralizer (j x)))
    ∃ e : LeftQuotient (B.centralizer x) ≃ᵐ LeftQuotient (C.centralizer (j x)),
      (∀ g, e (leftQuotientMap _ g) = leftQuotientMap _ (i g)) ∧
      ∀ (ν : Measure (LeftQuotient (B.centralizer x))) (f : H → ℂ),
        B.orbitalIntegral x ν (f ∘ j) = C.orbitalIntegral (j x) (ν.map e) f

set_option maxHeartbeats 3000000 in
/-- Consequences (1)–(3) of III.2.3 and the orbital integral comparison
of III.2.4, for the scheme data in the rational base-point chart. -/
def InnerOrbitStatement : Prop :=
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
    InnerOrbitComparison (hm.innerAction.pointAut R a) (G.affinePointsTarget i L)
      (fun x => x ≫ j) ((GroupScheme.center H).carrier R)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InnerOrbitStatement
