import Langlands.Ngo.Hitchin.GerbeDiscOrbit
import Langlands.Ngo.Hitchin.KostantPicardAction
import Langlands.Ngo.CameralLieCentralizer

/-! # The disc product for the line-twisted pinned form -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
open Hitchin
namespace ToralTwist.KostantPair.Centralizer

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {P : RootDatum I M N} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {Θ : Type v} [Group Θ]
  {ρ : EtaleRightTorsor S Θ} {α : Θ →* P.Aut} {A : ToralTwist f ρ α}
  {β : Θ →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {sectionMap : toralBase k p.rootDatum ⟶ vectorScheme G}
  {K : KostantPair p e A B V W U χ sectionMap}
  {q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) sectionMap) ⟶
    universalCentralizer (adjointAction G)}
  (H : K.Centralizer q) (hg : GoodCharacteristic k p.base) (D : LineBundle S)

local notation "X₀" => Over.mk f
local notation "Q₀" => KostantPair.squareAction hg K (Centralizer.base H) (Centralizer.lie H)
local notation "L₀" => scalarTwist (SquareAction.space Q₀) D
local notation "T₀" => scalarTwist (SquareAction.base Q₀) D
local notation "χ₀" => Hitchin.Dilation.Equivariant.map (SquareAction.equivariant Q₀) L₀ T₀
local notation "h₀" => SquareAction.invariant_twist Q₀ L₀ T₀

/-- Affineness survives both twists of the characteristic morphism. -/
theorem lineCharacteristic_affine : IsAffineHom (χ₀).left := by
  have : IsZariskiLocalAtTarget @IsAffineHom.{u} := by infer_instance
  apply Hitchin.Dilation.Equivariant.map_property (Q₀).equivariant L₀ T₀ @IsAffineHom
  have := A.affineBase
  have : IsAffineHom (K.pair.characteristic.left ≫ A.base.bundle.hom) := by
    rw [Over.w]
    exact U.affine
  exact IsAffineHom.of_comp K.pair.characteristic.left A.base.bundle.hom

/-- Every field over the twisted regular semisimple base belongs to the
regular open of the twisted Lie scheme. -/
theorem lineRegular_preimage : (χ₀).left ⁻¹ᵁ H.base.twistedRegular D ≤
    (L₀).twistOpen K.regular := by
  intro z hz
  obtain ⟨Z, x, _, ⟨d⟩, y, rfl⟩ := exists_framed_neighborhood D (L₀).bundle z
  change y ∈ (x ≫ χ₀).left ⁻¹ᵁ H.base.twistedRegular D at hz
  change y ∈ x.left ⁻¹ᵁ (L₀).twistOpen K.regular
  rw [H.base.preimage_twistedRegular d] at hz
  change y ∈ ((T₀).chart d (x ≫ χ₀)).left ⁻¹ᵁ A.regular at hz
  rw [Hitchin.Dilation.Equivariant.map_chart] at hz
  rw [LineTwist.preimage_twistOpen _ (K.regular_stable hg twistedRegularOrbit H.lie) d x]
  exact K.regularSemisimple_le_regular hg twistedRegularOrbit hz

open FamilyDisc

variable [PerfectField k] [hsmo : SmoothOfRelativeDimension 1 (Over.mk f).hom] [hsep : IsSeparated (Over.mk f).hom]

variable (R : CommAlgCat.{u} k) (s : Finset (Over.mk f).left)
variable (δ : ∀ x : s, Coordinate (k := k) (Over.mk f) x.val)
variable (hs : ∀ x : s, IsClosed ({x.val} : Set (Over.mk f).left))
variable (a : Parameter (Over.mk f) (H.base.twistedBase D) (test R))
variable (Y : H.lineHiggsFiber hg D a)

/-- The characteristic parameter takes values in the twisted regular
semisimple locus away from the chosen discs. -/
abbrev lineRegularAway : Prop :=
  ∀ y : (away (k := k) X₀ R s hs).left, a.left ((away (k := k) X₀ R s hs).hom y) ∈ H.base.twistedRegular D

variable (hi : H.lineRegularAway D R s hs a)

/-- Glue the local modifications of `Y` and twist by a torsor under the full
line-twisted centralizer. -/
def lineProductMap :
    letI := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
    let hr := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
    letI := hr.isAffineHom
    letI := hr.smooth
    letI := H.lineCharacteristic_affine hg D
    DiscProduct.PairFactors (k := k) (G := B.bundle) X₀ R s δ hs a χ₀ h₀ Y ×
      Picard X₀ (H.lineGroup D) a ⥤ H.lineHiggsFiber hg D a :=
  letI := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
  let hr := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  letI := hr.isAffineHom
  letI := hr.smooth
  letI := H.lineCharacteristic_affine hg D
  letI := H.lineGroup_affine D
  DiscProduct.productMap (k := k) (G := B.bundle) (J := H.lineGroup D) X₀ R s δ hs a χ₀ h₀ Y
    (H.lineEvaluation hg D)

/-- The open orbit, with its comparison to translation on global pairs. -/
def linePairOrbit :
    letI := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
    let hr := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
    letI := hr.isAffineHom
    letI := hr.smooth
    letI := H.lineCharacteristic_affine hg D
    letI := H.lineGroup_affine D
    letI := H.lineGroup_smooth D
    DiscProduct.PairOrbit (k := k) (G := B.bundle) (J := H.lineGroup D) X₀ R s δ hs a χ₀ h₀ Y
      (H.lineEvaluation hg D) :=
  letI := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
  let hr := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  letI := hr.isAffineHom
  letI := hr.smooth
  letI := H.lineCharacteristic_affine hg D
  letI := H.lineGroup_affine D
  letI := H.lineGroup_smooth D
  DiscProduct.gerbePairOrbit (k := k) (G := B.bundle) (J := H.lineGroup D) X₀ R s δ hs a χ₀ h₀ Y
    (H.lineEvaluation hg D) (lineGerbe H hg D) (H.lineRegular_preimage hg D) (by rintro _ ⟨y, rfl⟩; exact hi y)

include hi in
/-- The product map reaches every pair if the centralizer torsors at the
punctures have sections. -/
theorem lineProductMap_essSurj (ht : DiscProduct.PunctureSections (k := k) X₀ R s δ a (H.lineGroup D)) :
    (H.lineProductMap hg D R s δ hs a Y).EssSurj := by
  let _ := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
  have hr := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  have := hr.isAffineHom
  have := hr.smooth
  have := H.lineCharacteristic_affine hg D
  have := H.lineGroup_affine D
  have := H.lineGroup_smooth D
  exact DiscProduct.productMap_essSurj_of_punctures (k := k) (G := B.bundle) (J := H.lineGroup D)
    X₀ R s δ hs a χ₀ h₀ Y (H.lineEvaluation hg D) (lineGerbe H hg D)
    (H.lineRegular_preimage hg D) (by rintro _ ⟨y, rfl⟩; exact hi y) ht

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
