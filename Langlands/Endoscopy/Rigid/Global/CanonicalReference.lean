import Langlands.Endoscopy.Rigid.Global.ReferenceIndependence
import Langlands.Endoscopy.Rigid.Global.CanonicalClassProof
import Langlands.Endoscopy.Rigid.Global.ThetaSurjectivityProof
import Langlands.Endoscopy.Rigid.Global.TorusDualityStatement

/-! # The corrected family at a rational pair for the canonical gerbe -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.RefinedFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data CoverDiagram
open GroupScheme.GaloisPointComparison TransferFactor
open Stabilization.Elliptic Stabilization.StandardModel
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} {R : Langlands.Endoscopy.Global.Realization D}
  {B : CoverDiagram S.twist.star.G} {a : CompatibleChoices B.p}
  {l : CommonLift D S.dualModel a} {b : Choice F R.group.G} (P : RefinedFamily R l b)
  {s : Choice F S.twist.star.G} (w : TorusMatch P.center s)
  (t : rationalPoints b.torus.toGrp)

local notation "K" => AlgebraicClosure F
local notation "ι" => settingEmbeddings S

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F}
  (C : B.Family hH hψ E W) (hW : W.IsCanonical) (x : rationalPoints H)

section Place

variable {P w} {v : Place F} (A : P.FactorInput w v)

/-- The quasi-split factor has the stable-conjugacy law for a pinned
realization of some refinement obtained from the common lift. -/
def FactorInput.HasStableRealization : Prop :=
  ∃ (c : CentralAdjustment (D.localizeStandard v)) (r : l.LocalFactors c),
    Nonempty (A.Pinning r) ∧ A.Stable hW r

/-- An actual corrected value, allowing the local refinement and all
witnesses of the rigid factor to vary. -/
def FactorInput.IsCorrectedValue (y : ℂ) : Prop :=
  ∃ (c : CentralAdjustment (D.localizeStandard v)) (r : l.LocalFactors c),
    Nonempty (A.Pinning r) ∧ A.Stable hW r ∧
      ∃ z, A.IsValue t C hW x r z ∧ y = (correctionAt (s := s) C hW r : ℂ) * z

theorem FactorInput.isCorrectedValue_iff
    (hs : Rigid.pointCentralizer (sectionPoint K (w.originalSection t)).val ≤
      pointSubgroup K s.inclusion)
    (hb : Rigid.pointCentralizer (sectionPoint K (rationalPoints.map b.inclusion t)).val ≤
      pointSubgroup K b.inclusion)
    (d : ReferenceLift C s (sectionPoint K (w.originalSection t)) (sectionPoint K x))
    (ha : A.HasStableRealization hW) {c : CentralAdjustment (D.localizeStandard v)}
    (r : l.LocalFactors c) (y : ℂ) :
    A.IsCorrectedValue t C hW x y ↔ y = P.correctedReferenceValue w r d hW (A.eval t) := by
  constructor
  · rintro ⟨c', r', ⟨J⟩, hΔ, z, hz, rfl⟩
    exact (A.corrected_eq t hW r' d hs hb J hΔ hz).trans
      (P.correctedReferenceValue_congr w r' d hW r _)
  · rintro rfl
    obtain ⟨c', r', J, hΔ⟩ := ha
    exact ⟨c', r', J, hΔ, _, A.isValue_reference t hW r' hs d,
      P.correctedReferenceValue_congr w r d hW r' _⟩

end Place

variable (A : ∀ v, P.FactorInput w v)

/-- Uniqueness of the family and its reference product for any coherent
lift on a representative of the canonical class. -/
theorem unique_reference (ht : TorusDualityStatement.{0}) {T : Tower F}
    (hT : T.Admissible ι) (hE : E.toClass.IsCanonical T)
    (hs : Rigid.pointCentralizer (sectionPoint K (w.originalSection t)).val ≤
      pointSubgroup K s.inclusion)
    (hb : Rigid.pointCentralizer (sectionPoint K (rationalPoints.map b.inclusion t)).val ≤
      pointSubgroup K b.inclusion)
    (hc : ∃ u : S.twist.star.G.affinePoints (CommAlgCat.of F K),
      isoPoints ψ (u * (sectionPoint K (w.originalSection t)).val * u⁻¹) = (sectionPoint K x).val)
    (ha : ∀ v, (A v).HasStableRealization hW)
    (hf : (Function.mulSupport fun v => (A v).eval t).Finite) :
    ∃ f : Place F → ℂ, (∀ g : Place F → ℂ,
      (∀ v, (A v).IsCorrectedValue t C hW x (g v)) ↔ g = f) ∧
      TransferFactor.Global.HasFiniteProduct f (∏ᶠ v, (A v).eval t) := by
  obtain ⟨I, _, _, _, _, hi⟩ := ht F ι T hT E.toClass hE E E.represents_toClass
  obtain ⟨d⟩ := referenceLift_nonempty C s hs hc
  let c := fun v => Classical.choice (CentralAdjustment.nonempty (D.localizeStandard v))
  let r := fun v => Classical.choice (l.localFactors_nonempty (c v) B.quotient)
  refine ⟨fun v => P.correctedReferenceValue w (r v) d hW ((A v).eval t), ?_,
    P.correctedReferenceValue_product w d hW hi hT.coversQuotients r hf⟩
  intro g
  exact (forall_congr' fun v => (A v).isCorrectedValue_iff t C hW x hs hb d (ha v) (r v) (g v)).trans
    funext_iff.symm

/-- Every choice of corrected values gives the same product, including
when the coherent lift changes. -/
theorem product_of_corrected (ht : TorusDualityStatement.{0}) {T : Tower F}
    (hT : T.Admissible ι) (hE : E.toClass.IsCanonical T)
    (hs : Rigid.pointCentralizer (sectionPoint K (w.originalSection t)).val ≤
      pointSubgroup K s.inclusion)
    (hb : Rigid.pointCentralizer (sectionPoint K (rationalPoints.map b.inclusion t)).val ≤
      pointSubgroup K b.inclusion)
    (hc : ∃ u : S.twist.star.G.affinePoints (CommAlgCat.of F K),
      isoPoints ψ (u * (sectionPoint K (w.originalSection t)).val * u⁻¹) = (sectionPoint K x).val)
    {g : Place F → ℂ} (hg : ∀ v, (A v).IsCorrectedValue t C hW x (g v))
    {z : ℂ} (hf : TransferFactor.Global.HasFiniteProduct (fun v => (A v).eval t) z) :
    TransferFactor.Global.HasFiniteProduct g z := by
  have ha : ∀ v, (A v).HasStableRealization hW := by
    intro v
    obtain ⟨c, r, J, hΔ, _⟩ := hg v
    exact ⟨c, r, J, hΔ⟩
  obtain ⟨f, hun, hprod⟩ := P.unique_reference w t C hW x A ht hT hE hs hb hc ha hf.1
  rw [(hun g).mp hg]
  exact ⟨hprod.1, hprod.2.trans hf.2⟩

/-- Coherent twists built using the canonical class and the finite central lift. -/
def referenceTwists (B : CoverDiagram S.twist.star.G) (hH : IsConnectedReductive H)
    (hψ : IsGeometricInner ψ) (hι : CoversQuotients (settingEmbeddings S)) :
    B.Family hH hψ (canonicalGerbe canonicalClassStatement hι.admissible_tower)
      (canonicalLocals F) :=
  B.canonicalFamily hH hψ canonicalClassStatement thetaSurjectivity hι.admissible_tower

/-- In particular no choice of a coherent lift is required as input. -/
theorem canonical_reference (hH : IsConnectedReductive H) (hψ : IsGeometricInner ψ)
    (ht : TorusDualityStatement.{0}) (hι : CoversQuotients ι)
    (hs : Rigid.pointCentralizer (sectionPoint K (w.originalSection t)).val ≤
      pointSubgroup K s.inclusion)
    (hb : Rigid.pointCentralizer (sectionPoint K (rationalPoints.map b.inclusion t)).val ≤
      pointSubgroup K b.inclusion)
    (hc : ∃ u : S.twist.star.G.affinePoints (CommAlgCat.of F K),
      isoPoints ψ (u * (sectionPoint K (w.originalSection t)).val * u⁻¹) = (sectionPoint K x).val)
    (ha : ∀ v, (A v).HasStableRealization (canonicalLocals_spec F))
    (hf : (Function.mulSupport fun v => (A v).eval t).Finite) :
    ∃ f : Place F → ℂ, (∀ g : Place F → ℂ,
      (∀ v, (A v).IsCorrectedValue t (referenceTwists B hH hψ hι) (canonicalLocals_spec F)
        x (g v)) ↔ g = f) ∧ TransferFactor.Global.HasFiniteProduct f (∏ᶠ v, (A v).eval t) := by
  apply P.unique_reference w t _ _ x A ht hι.admissible_tower _ hs hb hc ha hf
  rw [PExtension.represents_iff.mp (canonicalGerbe_represents canonicalClassStatement
    hι.admissible_tower)]
  exact canonicalClass_spec canonicalClassStatement hι.admissible_tower

end Langlands.Endoscopy.Rigid.Global.RefinedFamily
