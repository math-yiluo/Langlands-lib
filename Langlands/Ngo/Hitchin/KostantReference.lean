import Langlands.Ngo.Hitchin.KostantLoopProduct
import Langlands.Ngo.KostantSquareRootProof

/-! # The square-root reference object for the geometric product -/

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

open FamilyDisc
open scoped HiggsPair

namespace Hitchin

section
variable {B : Scheme.{u}} (X : Over B) {C V : Over X.left} {G : GroupScheme X.left}
  [ModObj G.X V] (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) {T : Over B}
  (a : Parameter X C T) (Y : HiggsPair G V)
  (ha : (family X T).hom ≫ Y.characteristic χ h = a.left)

/-- An object of the specified fibre by pullback from the curve. -/
def HiggsPair.inFiber : HiggsFiber X a χ h := by
  refine ⟨Y.pullback (family X T).hom, Over.OverMorphism.ext ?_⟩
  exact (Y.characteristic_pullback χ h (family X T).hom).trans ha

/-- The good open of this object is the inverse image of the original one. -/
theorem HiggsPair.inFiber_fieldOpen (O : V.left.Opens) :
    (Y.inFiber X χ h a ha).pair.fieldOpen (pullback.fst V.hom (family X T).hom ⁻¹ᵁ O) =
      (family X T).hom ⁻¹ᵁ Y.fieldOpen O :=
  Y.fieldOpen_pullback O (family X T).hom
end

section
variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {C : Over X.left}
local notation "T₁" => test (CommAlgCat.of k k)

local instance selfIso : IsIso (family X T₁).hom := by
  have : IsIso (T₁).hom := by
    change IsIso (Spec.map (𝟙 (CommRingCat.of k)))
    infer_instance
  exact inferInstanceAs (IsIso (pullback.snd (T₁).hom X.hom))

/-- A parameter on the self-test read as a section over the original curve. -/
def curveSection (a : Parameter X C T₁) : Over.mk (𝟙 X.left) ⟶ C :=
  Over.homMk (inv (family X T₁).hom ≫ a.left) (by
    rw [Category.assoc, Over.w, IsIso.inv_hom_id]
    rfl)

theorem curveSection_spec (a : Parameter X C T₁) :
    (family X T₁).hom ≫ (curveSection X a).left = a.left := by
  change (family X T₁).hom ≫ inv (family X T₁).hom ≫ a.left = a.left
  rw [IsIso.hom_inv_id_assoc]
end

end Hitchin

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

variable {L : LineBundle S} (θ : Scheme.Modules.tensorObj L.obj L.obj ≅ D.obj)
local notation "T₁" => test (CommAlgCat.of k k)
variable (a : Parameter (Over.mk f) (H.base.twistedBase D) (test (k := k) (CommAlgCat.of k k)))

local notation "Y₀" => KostantPair.regularHiggs K hg twistedRegularOrbit (Centralizer.base H)
  (Centralizer.lie H) kostantSquareRoot θ L₀ T₀ (curveSection (k := k) X₀ a)

/-- The reference in the actual fibre at any ground-field parameter. -/
def kostantReference : H.lineHiggsFiber hg D a := by
  letI := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
  refine HiggsPair.inFiber (G := B.bundle) X₀ χ₀ h₀ a (Y₀).pair ?_
  exact (congrArg ((family X₀ T₁).hom ≫ ·) (Y₀).characteristic).trans (curveSection_spec (k := k) X₀ a)

/-- The reference is regular everywhere, even over the discriminant. -/
theorem kostantReference_regular :
    letI := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
    (H.kostantReference hg D θ a).pair.fieldOpen
      (pullback.fst (L₀).bundle.hom (family X₀ T₁).hom ⁻¹ᵁ (L₀).twistOpen K.regular) = ⊤ := by
  let _ := Hitchin.Dilation.Commutes.action (Q₀).commutes L₀
  have h := K.regularHiggs_fieldOpen hg twistedRegularOrbit H.base H.lie kostantSquareRoot
    θ L₀ T₀ (curveSection (k := k) X₀ a)
  refine ((Y₀).pair.fieldOpen_pullback ((L₀).twistOpen K.regular) (family X₀ T₁).hom).trans ?_
  exact congrArg (fun W => (family X₀ T₁).hom ⁻¹ᵁ W) h

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  [P.IsReduced]
  (ha : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (α d).weightEquiv (e.weightEquiv x))
variable [Finite Θ] [IsAlgClosed k]
  [SmoothOfRelativeDimension 1 (Over.mk f).hom] [IsSeparated (Over.mk f).hom]
variable (s : Finset (Over.mk f).left) (δ : ∀ x : s, Coordinate (k := k) (Over.mk f) x.val)
variable (hs : ∀ x : s, IsClosed ({x.val} : Set (Over.mk f).left))
variable (hi : H.lineRegularAway D (CommAlgCat.of k k) s hs a)

/-- The geometric loop presentation with the reference supplied by the square root. -/
def kostantLoopProduct :=
  H.geometricLoopProduct hg D ha k s δ hs a (H.kostantReference hg D θ a) hi

end ToralTwist.KostantPair.Centralizer
end Langlands.Ngo
