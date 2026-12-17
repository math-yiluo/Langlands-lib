import Langlands.Endoscopy.Weighted.KostantBigCell
import Langlands.Endoscopy.Weighted.KostantPinning

/-! # The normalizer correction for a normalized Kostant lift -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The product in the Weyl group in the given order. -/
def simpleWord (L : List p.base.support) : p.rootDatum.weylGroup :=
  (L.map fun a => RootPairing.weylGroup.ofIdx p.rootDatum a.val).prod

/-- A word of minimal length representing `w`. -/
def IsReducedSimpleWord (w : p.rootDatum.weylGroup) (L : List p.base.support) : Prop :=
  simpleWord p L = w ∧ ∀ M, simpleWord p M = w → L.length ≤ M.length

/-- Roots in the inversion set for the correction at `w`. -/
def correctionRoots (w : p.rootDatum.weylGroup) : Finset p.rootIndex := by
  classical
  letI := Fintype.ofFinite p.rootIndex
  exact Finset.univ.filter fun i => 0 < p.base.height i ∧
    ∃ j, p.base.height j < 0 ∧ w • p.rootDatum.root j = p.rootDatum.root i

/-- Value of a coroot on a unit. -/
def cartanCoroot (i : p.rootIndex) (t : kˣ) : Lie.AffinePoints p.torus.toGrp k :=
  (Gm.affinePointsEquiv (R := CommRingCat.of k)
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).hom).symm t ≫
      (CommGroupScheme.groupHom (p.rootDatum.coroot i)).hom.hom

/-- Waldspurger's torus correction, with no inversion of the root values. -/
def cartanCorrection (z : RegularCartan p) (w : p.rootDatum.weylGroup) :
    Lie.AffinePoints G k :=
  (∏ i ∈ correctionRoots p w, cartanCoroot p i (z.value i)) ≫ p.inclusion.hom.hom

/-- Evaluate a one-parameter additive map. -/
def simpleRootPoint (x : Ga k ⟶ G) (t : k) : Lie.AffinePoints G k :=
  VectorGroup.affinePoint (R := CommRingCat.of k) (d := 1)
    (CommAlgCat.of k k) (fun _ => t) ≫ x.hom.hom

variable {p} {c : p.base.support → ℤ}

/-- The positive-negative-positive representative in the aligned pinning. -/
def KostantRootMaps.simpleLift (r : KostantRootMaps p c) (a : p.base.support) :
    Lie.AffinePoints G k :=
  simpleRootPoint (r.pos a) 1 * simpleRootPoint (r.neg a) (-1) * simpleRootPoint (r.pos a) 1

/-- The torus correction followed by the word of pinned representatives. -/
def KostantRootMaps.correction (r : KostantRootMaps p c) (z : RegularCartan p)
    (w : p.rootDatum.weylGroup) (L : List p.base.support) : Lie.AffinePoints G k :=
  cartanCorrection p z w * (L.map r.simpleLift).prod

/-- The right action on Cartan points by precomposition on functions.
Thus `H'` is the inverse Weyl translate of `z.vector`. -/
def IsCartanTranslate (z : RegularCartan p) (w : p.rootDatum.weylGroup)
    (H' : Additive (lieKernel G k)) : Prop :=
  ∃ z' : RegularCartan p, z'.x = z.x.comp (toralAction k p.rootDatum w) ∧ H' = z'.vector

set_option maxHeartbeats 1200000 in
/-- Transition between normalized lifts and its specialization to actions
preserving the two unipotent groups and the Kostant value. -/
def KostantCorrectionStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ c, IsPrincipalExpansion p c → ∀ (r : KostantRootMaps p c) (z : RegularCartan p)
      (Y : Additive (lieKernel G k)), IsKostantValue p z.vector Y →
    ∃ C : Lie.AffinePoints G k, IsNormalizedKostantLift p z.vector Y C ∧
      ∀ w : p.rootDatum.weylGroup, (∃ L, IsReducedSimpleWord p w L) ∧
      ∀ L, IsReducedSimpleWord p w L →
        (∀ H', IsCartanTranslate z w H' →
          ∀ C', IsNormalizedKostantLift p H' Y C' → C⁻¹ * C' = r.correction z w L) ∧
        ∀ (Γ : Type v) [Group Γ] [MulDistribMulAction Γ (Lie.AffinePoints G k)]
          [MulAction Γ (Additive (lieKernel G k))] (σ : Γ), σ • Y = Y →
          (∀ g H, σ • adjoint G k g H = adjoint G k (σ • g) (σ • H)) →
          (∀ u ∈ kostantUPlus p, σ • u ∈ kostantUPlus p) →
          (∀ v ∈ kostantUMinus p, σ • v ∈ kostantUMinus p) →
          IsCartanTranslate z w (σ • z.vector) →
          C⁻¹ * (σ • C) = r.correction z w L

end Langlands.Endoscopy.Weighted
