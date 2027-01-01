import Langlands.Endoscopy.Rigid.Global.ClassicalReference
import Langlands.Endoscopy.Rigid.Global.CanonicalReference
import Langlands.Endoscopy.TransferFactor.AdelicIndependenceProof
import Langlands.Endoscopy.TransferFactor.AdelicOrbitProof
import Langlands.Endoscopy.TransferFactor.AdelicPairingProof
import Langlands.Endoscopy.TransferFactor.GlobalProductProof
import Langlands.Endoscopy.TransferFactor.GlobalWhittakerProof
import Langlands.Endoscopy.TransferFactor.RootProductProof
import Langlands.Endoscopy.TransferFactor.TorusLocalizationProof
import Langlands.Endoscopy.TransferFactor.TorusProductProof
import Langlands.Stabilization.Elliptic.TorusVariationProof

/-! # Whittaker normalization at a rational reference -/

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

open TransferFactor.Global

local instance : IsAffineHom S.twist.star.G.X.hom := S.twist.star.reductive.isAffineHom
local instance : LocallyOfFiniteType S.twist.star.G.X.hom := by
  have := S.twist.star.reductive.smooth
  infer_instance
local instance : IsAffineHom R.group.G.X.hom := R.group.reductive.isAffineHom
local instance : LocallyOfFiniteType R.group.G.X.hom := by
  have := R.group.reductive.smooth
  infer_instance

variable (A : ∀ v, P.FactorInput w v)
  (Q : TransferData F S.twist.star.G R.group.G S.W S.Wv)
  {p : LiftedTwist F S.twist.star.G S.twist.star.G}
  [IsAffineHom p.cover.X.hom] [LocallyOfFiniteType p.cover.X.hom]
  (d : WhittakerData p Q) (ε : TorusRootNumbers F)

local notation "γ" => rationalCoeffEquiv F R.group.G (rationalPoints.map b.inclusion t)
local notation "δ" => rationalCoeffEquiv F S.twist.star.G (w.originalSection t)

/-- The classical Whittaker family at the given rational endoscopic point,
using the same Weil data and matched torus as the rigid calculation. -/
structure IsWhittakerReference : Prop where
  group_eq : Q.L = S.L
  loc_eq : Q.loc = S.localization
  datum_eq : HEq Q.D D
  projection_eq : Q.q = S.projection.toMonoidHom
  realization : IsRealization p Q
  artin : HasArtinProduct ε
  admissible : IsAdmissibleEmbedding Q.dG Q.dH Q.ℓ.toAddMonoidHom s.inclusion b.inclusion w.u.inv
  whittaker : IsWhittakerFamily d ε γ (fun v g =>
    (A v).Δ (sectionAtPlace (rationalPoints.map b.inclusion t) v)
      (completedLocalPoint S.twist.star.G v g))

variable {P w t A Q d ε}
  (hw : P.IsWhittakerReference w t A Q d ε) (hnat : AdelicTorusNaturalityStatement)
  (hs : Rigid.pointCentralizer (sectionPoint (AlgebraicClosure F) (w.originalSection t)).val ≤
    pointSubgroup (AlgebraicClosure F) s.inclusion)
  (hb : Rigid.pointCentralizer (sectionPoint (AlgebraicClosure F)
    (rationalPoints.map b.inclusion t)).val ≤ pointSubgroup (AlgebraicClosure F) b.inclusion)

include hw hnat hs hb in
/-- The quasi-split reference product is one with finite multiplicative support. -/
theorem IsWhittakerReference.eval_product :
    HasFiniteProduct (fun v => (A v).eval t) 1 := by
  have hvan : TorusVariationVanishingStatement := by
    intro k _ _ J a _ y hy κ
    exact TorusVariationProof.hasAdelicTorusValue_of_isTorusVariation globalTorusTateNakayama
      adelicTorusLocalization adelicTorusLocalCompatibility a y hy κ
  have hi := w.isAdelicImage_diagonal t Q hw.admissible hs hb d
  have hp := (globalWhittaker globalTorusTateNakayama TransferFactor.Global.torusLocalization
    hnat hvan adelicOrbit adelicIndependence adelicPairing rootProduct torusProduct globalProduct
    p Q hw.realization d ε hw.artin).2 _ _ hw.whittaker _ hi
  have hr : MeetsRational (TransferFactor.Global.diagonal F S.twist.star.G δ) :=
    ⟨1, δ, by rw [one_mul, inv_one, mul_one]⟩
  obtain ⟨_, _, _, _, _, hu⟩ := adelicIndependence globalTorusTateNakayama hnat hvan
    adelicOrbit p Q hw.realization
  rw [hu _ _ hi hr] at hp
  simpa only [completedLocalPoint_diagonal, FactorInput.eval] using hp

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F}
  (C : B.Family hH hψ E W) (hW : W.IsCanonical) (x : rationalPoints H)

include hw hnat hs hb in
/-- The corrected product at the related rational pair, uniformly for
all coherent lifts and all pinned stable local realizations. -/
theorem IsWhittakerReference.corrected_product (ht : TorusDualityStatement.{0}) {T : Tower F}
    (hT : T.Admissible ι) (hE : E.toClass.IsCanonical T)
    (hc : ∃ u : S.twist.star.G.affinePoints (CommAlgCat.of F K),
      isoPoints ψ (u * (sectionPoint K (w.originalSection t)).val * u⁻¹) = (sectionPoint K x).val)
    {g : Place F → ℂ} (hg : ∀ v, (A v).IsCorrectedValue t C hW x (g v)) :
    HasFiniteProduct g 1 :=
  P.product_of_corrected w t C hW x A ht hT hE hs hb hc hg (hw.eval_product hnat hs hb)

include hw hnat hs hb in
/-- Existence and uniqueness using the constructed coherent twists. -/
theorem IsWhittakerReference.canonical (hH : IsConnectedReductive H) (hψ : IsGeometricInner ψ)
    (ht : TorusDualityStatement.{0}) (hι : CoversQuotients ι)
    (hc : ∃ u : S.twist.star.G.affinePoints (CommAlgCat.of F K),
      isoPoints ψ (u * (sectionPoint K (w.originalSection t)).val * u⁻¹) = (sectionPoint K x).val)
    (ha : ∀ v, (A v).HasStableRealization (canonicalLocals_spec F)) :
    ∃ f : Place F → ℂ, (∀ g : Place F → ℂ,
      (∀ v, (A v).IsCorrectedValue t (referenceTwists B hH hψ hι) (canonicalLocals_spec F)
        x (g v)) ↔ g = f) ∧ HasFiniteProduct f 1 := by
  have he := hw.eval_product hnat hs hb
  obtain ⟨f, hu, hp⟩ := P.canonical_reference w t x A hH hψ ht hι hs hb hc ha he.1
  exact ⟨f, hu, hp.1, hp.2.trans he.2⟩

end Langlands.Endoscopy.Rigid.Global.RefinedFamily
