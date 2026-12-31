import Langlands.Endoscopy.Rigid.Global.ReferenceFactor

/-! # Comparison of products at a matched rational reference pair -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Function

/-- Multiplying by a family of units of product one preserves the product
of a finitely supported family, including when a value vanishes. -/
theorem mul_units_product {α : Type*} {f : α → ℂ} {u : α → ℂˣ}
    (hf : (mulSupport f).Finite) (hu : (mulSupport u).Finite) (hp : (∏ᶠ i, u i) = 1) :
    (mulSupport fun i => f i * (u i : ℂ)).Finite ∧
    (∏ᶠ i, f i * (u i : ℂ)) = ∏ᶠ i, f i := by
  have h : (mulSupport fun i => (u i : ℂ)).Finite := hu.subset <| by
    intro i hi he
    exact hi (congrArg (fun x : ℂˣ => (x : ℂ)) he)
  refine ⟨(hf.union h).subset (mulSupport_mul _ _), ?_⟩
  have hc : (∏ᶠ i, (u i : ℂ)) = 1 := by
    change (∏ᶠ i, Units.coeHom ℂ (u i)) = 1
    rw [← (Units.coeHom ℂ).map_finprod hu, hp, map_one]
  rw [finprod_mul_distrib hf h, hc, mul_one]

namespace RefinedFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative Galois
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data CoverDiagram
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
  {v : Place F} {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c)

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F} {C : B.Family hH hψ E W}
  {δ : RationalPoint (AlgebraicClosure F) S.twist.star.G} {δ' : RationalPoint (AlgebraicClosure F) H}
  (d : ReferenceLift C s δ δ') (hW : W.IsCanonical)

local notation "ι" => settingEmbeddings S
local notation "y" => B.scFactorAt ι (B.scTori s) a r.parts v

/-- Apply the simply connected correction at the same place. -/
def correctedReferenceValue (z : ℂ) : ℂ :=
  (B.correction hW C.maps C.lift.val v y : ℂ) * P.referenceValue w r d hW z

theorem correctedReferenceValue_eq (z : ℂ) :
    P.correctedReferenceValue w r d hW z =
      z * (d.pairingTerm v hW y (P.matchedPoint w r) : ℂ) := by
  unfold correctedReferenceValue referenceValue ReferenceLift.pairingTerm
  rw [Units.val_mul, mul_left_comm]

theorem correctedReferenceValue_congr {c' : CentralAdjustment (D.localizeStandard v)}
    (r' : l.LocalFactors c') (z : ℂ) :
    P.correctedReferenceValue w r d hW z = P.correctedReferenceValue w r' d hW z := by
  rw [P.correctedReferenceValue_eq w r, P.correctedReferenceValue_eq w r',
    P.matchedPairing_congr w r d hW r']

/-- The corrected reference values have finite multiplicative support and
the same product as the quasi-split reference values. -/
theorem correctedReferenceValue_product {I : TorusFamily E} (hi : I.Localizes)
    (hι : CoversQuotients ι) {c : ∀ v, CentralAdjustment (D.localizeStandard v)}
    (r : ∀ v, l.LocalFactors (c v)) {z : Place F → ℂ} (hz : (mulSupport z).Finite) :
    let f := fun v => P.correctedReferenceValue w (r v) d hW (z v)
    (mulSupport f).Finite ∧ (∏ᶠ v, f v) = ∏ᶠ v, z v := by
  obtain ⟨hs, hp⟩ := P.matchedPairing_product w d hW hi hι r
  simp only [correctedReferenceValue_eq]
  exact mul_units_product hz hs hp

end RefinedFamily
end Langlands.Endoscopy.Rigid.Global
