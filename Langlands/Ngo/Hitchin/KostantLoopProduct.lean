import Langlands.Ngo.Hitchin.DiscLoopProduct

/-! # The pinned geometric product in loop coordinates -/

noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj
universe v w z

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

open FamilyDisc

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  [P.IsReduced]
  (ha : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (α d).weightEquiv (e.weightEquiv x))
variable [Finite Θ] [IsAlgClosed k]
  [SmoothOfRelativeDimension 1 (Over.mk f).hom] [IsSeparated (Over.mk f).hom]
variable (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
variable (s : Finset (Over.mk f).left) (δ : ∀ x : s, Coordinate (k := k) (Over.mk f) x.val)
variable (hs : ∀ x : s, IsClosed ({x.val} : Set (Over.mk f).left))
variable (a : Parameter (Over.mk f) (H.base.twistedBase D) (test (CommAlgCat.of k Ω)))
variable (Y : H.lineHiggsFiber hg D a) (hi : H.lineRegularAway D (CommAlgCat.of k Ω) s hs a)

/-- The geometric fibre in loop coordinates for a given reference object.
The local Springer points are defined in integral frames of that object. -/
def geometricLoopProduct :=
  letI := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
  let hr := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  letI := hr.isAffineHom
  letI := hr.smooth
  letI := H.lineCharacteristic_affine hg D
  letI := H.lineGroup_affine D
  letI := H.lineGroup_smooth D
  let frames := DiscProduct.geometricReferenceSections (k := k) (G := B.bundle) X₀ Ω s δ hs a
    χ₀ h₀ Y
  DiscProduct.loopPresentation (k := k) (G := B.bundle) (J := H.lineGroup D) X₀
    (CommAlgCat.of k Ω) s δ hs a χ₀ h₀ Y (H.lineEvaluation hg D) frames ((L₀).twistOpen K.regular)
    (lineGerbe H hg D) (H.lineRegular_preimage hg D) (by rintro _ ⟨y, rfl⟩; exact hi y)
    (H.linePunctureSections hg D ha Ω s δ hs a hi)

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
