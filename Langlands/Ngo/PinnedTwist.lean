import Langlands.Ngo.PinnedCharacteristic
import Langlands.Ngo.TwistedCharacteristic
import Langlands.Ngo.ToralTwistLinearization
import Langlands.Ngo.Endoscopy.Form

/-! # The Kostant pair on a form obtained by a pinned action -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z w' z'

namespace Langlands.Ngo

section Toral

variable (k : Type u) [CommRing k]
  {X X' : Type u} [AddCommGroup X] [AddCommGroup X']
  {I : Type w} {J : Type w'} {Y : Type z} {Y' : Type z'} [AddCommGroup Y] [AddCommGroup Y']
  {P : RootDatum I X Y} {Q : RootDatum J X' Y'} (e : RootPairing.Equiv P Q)
  (d : P.Aut) (a : Q.Aut) (h : ∀ x, e.weightEquiv (d.weightEquiv x) = a.weightEquiv (e.weightEquiv x))

include h in
theorem toralBaseIso_natural :
    (toralBaseTransport k Q a).asIso.hom ≫ (toralBaseIso k e).hom =
      (toralBaseIso k e).hom ≫ (toralBaseTransport k P d).asIso.hom := by
  have he : (toralTransport k Q a⁻¹).comp (toralAlgebraEquiv k e).toAlgHom =
      (toralAlgebraEquiv k e).toAlgHom.comp (toralTransport k P d⁻¹) := by
    apply toralAlgHom_ext
    intro x
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toralAlgebraEquiv_linear, toralTransport_linear]
    change toralLinear k (a.weightEquiv.symm (e.weightEquiv x)) =
      toralLinear k (e.weightEquiv (d.weightEquiv.symm x))
    apply congrArg (toralLinear k)
    rw [LinearEquiv.symm_apply_eq, ← h, LinearEquiv.apply_symm_apply]
  have hi : (invariantTransport k Q a⁻¹).comp (toralInvariantsEquiv k e).toAlgHom =
      (toralInvariantsEquiv k e).toAlgHom.comp (invariantTransport k P d⁻¹) := by
    apply AlgHom.ext
    intro y
    apply Subtype.ext
    exact DFunLike.congr_fun he y.val
  change (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (invariantTransport k Q a⁻¹)).op ≫
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (toralInvariantsEquiv k e).toAlgHom).op =
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (toralInvariantsEquiv k e).toAlgHom).op ≫
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (invariantTransport k P d⁻¹)).op
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun r => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom r).op) hi

include h in
theorem toralBaseIso_inv_natural :
    (toralBaseTransport k P d).asIso.hom ≫ (toralBaseIso k e).inv =
      (toralBaseIso k e).inv ≫ (toralBaseTransport k Q a).asIso.hom := by
  apply (cancel_mono (toralBaseIso k e).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    toralBaseIso_natural k e d a h, Iso.inv_hom_id_assoc]

end Toral

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} (e : RootPairing.Equiv p.rootDatum P)
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} (ha : PreservesPinningBase p e a)

/-- Transfer the action on the input datum to the actual based datum of the pinning. -/
def pinnedDatumAction (ha : PreservesPinningBase p e a) : D →* p.basedRootDatumAut where
  toFun d := ⟨e.symm.comp ((a d).comp e), ha d⟩
  map_one' := by
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective p.rootDatum
    ext x
    change e.weightEquiv.symm ((a 1).weightEquiv (e.weightEquiv x)) = x
    rw [map_one]
    exact e.weightEquiv.symm_apply_apply x
  map_mul' d b := by
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective p.rootDatum
    ext x
    change e.weightEquiv.symm ((a (d * b)).weightEquiv (e.weightEquiv x)) =
      e.weightEquiv.symm ((a d).weightEquiv (e.weightEquiv
        (e.weightEquiv.symm ((a b).weightEquiv (e.weightEquiv x)))))
    rw [map_mul, LinearEquiv.apply_symm_apply]
    rfl

omit [Finite I] in
theorem pinnedDatumAction_weight (d : D) (x : characterLattice p.torus) :
    e.weightEquiv ((pinnedDatumAction p e ha d).val.weightEquiv x) =
      (a d).weightEquiv (e.weightEquiv x) :=
  e.weightEquiv.apply_symm_apply _

abbrev pinnedGroupAction := p.basedRootDatumAutLift.comp (pinnedDatumAction p e ha)

section
variable (β : D →* p.basedRootDatumAut)
  (hβ : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (a d).weightEquiv (e.weightEquiv x))
  (A : ToralTwist f ρ a)
  (B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β)))
  (V : RelativeVector G) (W : RelativeVector ((GroupScheme.baseChange f).obj G))
  (U : RelativeVector B.bundle)

include hβ in
/-- Descent for a specified lift acting compatibly on the character lattice. -/
def ToralTwist.pinnedPairOfLift {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G} (hg : GoodCharacteristic k p.base)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) :
    ToralTwist.KostantPair p e A B V W U χ ε := by
  refine A.descendKostant p e B V W U χ ε hχ hε ?_ ?_
  · intro d
    let b := β d
    change vectorMap (p.basedRootDatumAutLift b).asIso.hom ≫ _ = _
    rw [← Category.assoc, hχ.pinned b, Category.assoc,
      toralBaseIso_inv_natural k e b.val (a d) (hβ d), Category.assoc]
  · intro d
    let b := β d
    rw [← Category.assoc, toralBaseIso_natural k e b.val (a d) (hβ d),
      Category.assoc, hε.pinned hχ hg b, Category.assoc]
    rfl
end

section
variable (A : ToralTwist f ρ a)
  (B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp (pinnedGroupAction p e ha)))
  (V : RelativeVector G) (W : RelativeVector ((GroupScheme.baseChange f).obj G))
  (U : RelativeVector B.bundle)

/-- The two pinned equivariances supply descent over the twisted quotient. -/
def ToralTwist.pinnedPair {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G} (hg : GoodCharacteristic k p.base)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) :
    ToralTwist.KostantPair p e A B V W U χ ε :=
  ToralTwist.pinnedPairOfLift p e (pinnedDatumAction p e ha)
    (pinnedDatumAction_weight p e ha) A B V W U hg hχ hε

theorem ToralTwist.exists_pinnedPair (H : ChevalleyRestrictionStatement.{u})
    (K : KostantSectionStatement.{u}) (hg : GoodCharacteristic k p.base) :
    ∃ χ ε, Nonempty (ToralTwist.KostantPair p e A B V W U χ ε) := by
  obtain ⟨r, hr, _⟩ := H k G p hg
  have hχ : IsCharacteristicMap p (characteristicMapOf p r) := ⟨r, hr, rfl⟩
  obtain ⟨ε, hε, _⟩ := K k G p hg _ hχ
  exact ⟨_, ε, ⟨A.pinnedPair p e ha B V W U hg hχ hε⟩⟩
end

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.GroupScheme.SplitExistence.ChevalleyData

section Form
variable (D₀ : BasedDatum.{u,u,u})

theorem splitDatum_preservesPinningBase (k : Type u) [Field k] :
    PreservesPinningBase (splitPinning D₀ k) (splitDatumEquiv D₀ k)
      (basedAutomorphisms D₀.datum D₀.base).subtype :=
  fun d i => (splitOuterEquiv D₀ k d).property i

variable {D₀} {σ : EtaleRightTorsor S (basedAutomorphisms D₀.datum D₀.base)}
  (A : ToralTwist f σ (basedAutomorphisms D₀.datum D₀.base).subtype)
  (B : PinnedForm D₀ f σ)
  (V : RelativeVector (splitGroup D₀ k))
  (W : RelativeVector ((GroupScheme.baseChange f).obj (splitGroup D₀ k)))
  (U : RelativeVector B.bundle)

set_option maxHeartbeats 1500000 in
/-- Specialization to the Chevalley realization of the input based datum. -/
def PinnedForm.kostantPair
    {χ : vectorScheme (splitGroup D₀ k) ⟶ toralBase k (splitPinning D₀ k).rootDatum}
    {ε : toralBase k (splitPinning D₀ k).rootDatum ⟶ vectorScheme (splitGroup D₀ k)}
    (hg : GoodCharacteristic k (splitPinning D₀ k).base)
    (hχ : IsCharacteristicMap (splitPinning D₀ k) χ)
    (hε : IsKostantSection (splitPinning D₀ k) χ ε) :
    ToralTwist.KostantPair (splitPinning D₀ k) (splitDatumEquiv D₀ k) A
      (τ := splitOuterAction D₀ k) B V W U χ ε :=
  ToralTwist.pinnedPairOfLift (splitPinning D₀ k) (splitDatumEquiv D₀ k)
    (splitOuterEquiv D₀ k).toMonoidHom
    (by
      intro d x
      let e := splitDatumEquiv D₀ k
      change e.weightEquiv (e.symm.weightEquiv (d.val.weightEquiv (e.symm.weightEquiv.symm x))) =
        d.val.weightEquiv (e.weightEquiv x)
      rw [show e.symm.weightEquiv = e.weightEquiv.symm by ext; rfl,
        LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]) A B V W U hg hχ hε

end Form
end Langlands.Ngo
