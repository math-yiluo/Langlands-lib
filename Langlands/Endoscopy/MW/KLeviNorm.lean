import Langlands.Endoscopy.MW.KLeviCoords
import Langlands.Endoscopy.MW.LeviNorm
import Langlands.Endoscopy.MW.KPinned

/-! # Corresponding pairs on a real K-space and a K-Levi space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor

attribute [local instance] componentAffine

variable {H J : GroupScheme (Spec (CommRingCat.of ℝ))}
  [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] {θ : H ≅ H} {φ : J ≅ J}

namespace KSpace
variable (K : KSpace)

/-- One geometric norm chart per component with a common endoscopic space. -/
abbrev ChartFamily (θ : H ≅ H) := ∀ i, NormChart (geometricTwist (K.θ i)) (geometricTwist θ)

/-- Correspondence with strong regularity tested at the indexed ambient source. -/
def D (N : K.ChartFamily θ) (δ : rationalPoints H) (p : K.points) : Prop :=
  LeviNorm.D (N p.1) δ p.2

/-- Corresponding pairs with explicit component labels. -/
abbrev Rows (N : K.ChartFamily θ) :=
  Σ i, {d : rationalPoints H × (K.family.component i).points // LeviNorm.D (N i) d.1 d.2}

/-- Corresponding pairs written with a point of the disjoint union. -/
abbrev Pairs (N : K.ChartFamily θ) := {d : rationalPoints H × K.points // K.D N d.1 d.2}

end KSpace

namespace KLeviSpace
variable {K : KSpace} (L : KLeviSpace K)

local instance leviAffine {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    (A : ParabolicPair G) : IsAffineHom A.M.X.hom := A.levi.isConnectedReductive.isAffineHom

/-- Only the indices admitting the specified parabolic class participate. -/
abbrev ChartFamily (φ : J ≅ J) :=
  ∀ i : L.support, NormChart (geometricTwist (L.part i).origin.actM) (geometricTwist φ)

def D (n : L.ChartFamily φ) (δ : rationalPoints J) (p : L.points) : Prop :=
  LeviNorm.D (n p.1) δ p.2

/-- Correspondence restricted to ambient strong regularity on the source. -/
abbrev StrongPairs (n : L.ChartFamily φ) :=
  {d : rationalPoints J × L.points // L.D n d.1 d.2 ∧
    StronglyRegular (K.θ d.2.1.val) (L.embedAt d.2.1 d.2.2)}

/-- Alignment with the same endoscopic inclusion on every retained component. -/
def Aligned (R : LeviNorm.Inclusion θ φ) (n : L.ChartFamily φ) (N : K.ChartFamily θ) : Prop :=
  ∀ i : L.support, LeviNorm.Aligned (L.part i).normInclusion R (n i) (N i.val)

end KLeviSpace

attribute [local instance] KLeviSpace.leviAffine

/-- The disjoint union prescription, relevance as nonemptiness of a component,
and the forward comparison with the ambient strong regularity condition. -/
def KLeviNormStatement : Prop :=
  ∀ (K : KSpace) {H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom H.X.hom]
    {θ : H ≅ H} (N : K.ChartFamily θ),
    (∃ e : K.Rows N ≃ K.Pairs N, ∀ d, (e d).val = (d.2.val.1, ⟨d.1, d.2.val.2⟩)) ∧
    (Nonempty (K.Pairs N) ↔ ∃ i δ p, LeviNorm.D (N i) δ p) ∧
    (∀ A : LeviSpace θ, Function.Injective A.normInclusion.rational) ∧
    ∀ (L : KLeviSpace K) {J : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom J.X.hom]
      {φ : J ≅ J} (R : LeviNorm.Inclusion θ φ) (n : L.ChartFamily φ),
      (∀ i : L.support, (N i.val).WeylCompatibility) → (∀ i, (n i).WeylCompatibility) →
      L.Aligned R n N →
      (∀ (i : L.support) δ p, (n i).Related δ p →
        (N i.val).Related (R.geometric δ) ((L.part i).normInclusion.geometric p)) ∧
      (∀ δ (p : L.points), p.2 ∈ normFiber (n p.1) δ →
        (L.embed p).2 ∈ normFiber (N (L.embed p).1) (R.rational δ)) ∧
      (∀ δ (p : L.points), L.D n δ p →
        (K.D N (R.rational δ) (L.embed p) ↔
          StronglyRegular (K.θ p.1.val) (L.embedAt p.1 p.2))) ∧
      (Function.Injective R.rational → ∃ f : L.StrongPairs n ↪ K.Pairs N,
        ∀ d, (f d).val = (R.rational d.val.1, L.embed d.val.2))

end Langlands.Endoscopy.MW
