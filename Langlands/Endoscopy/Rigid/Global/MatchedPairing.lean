import Langlands.Endoscopy.Rigid.Global.TorusMatch
import Langlands.Endoscopy.Rigid.Global.RefinedCoordinates

/-! # Cancellation of the local adjustments on a matched reference torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.RefinedFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative Galois
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data CoverDiagram
open Stabilization.Elliptic Stabilization.StandardModel
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} {R : Langlands.Endoscopy.Global.Realization D}
  {B : CoverDiagram S.twist.star.G} {a : CompatibleChoices B.p}
  {l : CommonLift D S.dualModel a} {b : Choice F R.group.G} (P : RefinedFamily R l b)
  {s : Choice F S.twist.star.G} (w : TorusMatch P.center s)
  {v : Place F} {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c)

local notation "K" => AlgebraicClosure F
local notation "ι" => settingEmbeddings S
local notation "T" => B.scTorusPair s
local notation "U" => B.groupTorusPair s
local notation "hT" => B.scTorusPair_valid s
local notation "hU" => B.groupTorusPair_valid s

/-- The character of the adjoint torus given by the single global lift. -/
def commonCharacter : Multiplicative (Ylat F K (T).Sbar) →* ℂˣ :=
  l.sc.comp ((LinearMap.fst ℤ _ _).comp w.coordinates).toAddMonoidHom.toMultiplicative

/-- The transported local refinement on the matched torus. -/
def matchedPoint : TorusDualPlus («K» := AlgebraicClosure (Completion v)) (completedPair U v) :=
  P.onTorus r s w.u.hom w.ubar.hom w.comm

theorem matchedPoint_coordinates (x : (B.scTori s).target.lattice K) :
    torusPlaceCoordinates ι hU v (P.matchedPoint w r)
      (ofAdd (latticeMap («K» := K) (B.quotientTorusMap s) x)) =
      (l.sc * r.parts.sc) (ofAdd (w.coordinates x).1) := by
  refine (P.onTorus_coordinates r s w.u.hom w.ubar.hom w.comm _).trans ?_
  refine (P.barPoint_apply r _).trans ?_
  change (l.sc * r.parts.sc) (ofAdd (w.coordinates x).1) *
    r.parts.connected (ofAdd (w.coordinates x).2) = _
  rw [(w.coordinates_project x).2, ofAdd_zero, map_one, mul_one]

/-- The local central factor cancels on all geometric cocharacters. -/
theorem correctedPoint_eq :
    torusPlaceCoordinates ι hT v (B.correctedPoint s v
      (B.scFactorAt ι (B.scTori s) a r.parts v) (P.matchedPoint w r)) = P.commonCharacter w := by
  apply MonoidHom.ext
  intro z
  let x : (B.scTori s).target.lattice K := z.toAdd
  refine (B.correctedPoint_coordinates s ι v _ _ x).trans ?_
  refine (congrArg₂ (· / ·) (P.matchedPoint_coordinates w r x)
    (B.scRestriction_factor_coordinates ι s a r.parts v x (w.coordinates x).1
      (w.coordinates_project x).1)).trans ?_
  rw [MonoidHom.mul_apply, mul_div_cancel_right]
  rfl

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F} {C : B.Family hH hψ E W}
  {δ : RationalPoint (AlgebraicClosure F) S.twist.star.G} {δ' : RationalPoint (AlgebraicClosure F) H}
  (d : ReferenceLift C s δ δ') (hW : W.IsCanonical)

/-- With global choices fixed, neither the local central adjustment nor
its factorization changes the pairing contribution. -/
theorem matchedPairing_congr {c' : CentralAdjustment (D.localizeStandard v)} (r' : l.LocalFactors c') :
    d.pairingTerm v hW (B.scFactorAt ι (B.scTori s) a r.parts v) (P.matchedPoint w r) =
      d.pairingTerm v hW (B.scFactorAt ι (B.scTori s) a r'.parts v) (P.matchedPoint w r') :=
  d.pairingTerm_congr v hW _ _ _ _ ((P.correctedPoint_eq w r).trans (P.correctedPoint_eq w r').symm)

/-- For a rational reference lift the pairing contributions have finite
multiplicative support and product one. -/
theorem matchedPairing_product {I : TorusFamily E} (hi : I.Localizes) (hι : CoversQuotients ι)
    {c : ∀ v, CentralAdjustment (D.localizeStandard v)} (r : ∀ v, l.LocalFactors (c v)) :
    let f := fun v => d.pairingTerm v hW (B.scFactorAt ι (B.scTori s) a (r v).parts v)
      (P.matchedPoint w (r v))
    (Function.mulSupport f).Finite ∧ (∏ᶠ v, f v) = 1 :=
  d.pairingTerm_product hW hi hι (fun v => B.scFactorAt ι (B.scTori s) a (r v).parts v)
    (fun v => P.matchedPoint w (r v)) ⟨P.commonCharacter w, fun v => P.correctedPoint_eq w (r v)⟩

end Langlands.Endoscopy.Rigid.Global.RefinedFamily
