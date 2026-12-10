import Langlands.Shimura.PEL.HarrisGlobalBoundedAction
import Langlands.Shimura.PEL.HarrisCMOrdinaryGlobalAction

/-! # Base change of the global compatible action scheme and its quasi-compactness -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel (locallyNoetherianTestMap)
open Langlands.GroupScheme.Cartier

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀))
    {T₀ : Finset (Global.FinitePlace K)}
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T₀ : Set (Global.FinitePlace K)).integer K))

local notation "𝔒" => D.harrisHodgePELIntegralOrder C

local notation "Tests" S₀:max => ObjectProperty.FullSubcategory
  (fun T : Over S₀ => IsLocallyNoetherian T.left)

section BaseChange

variable {S S' : Scheme.{0}}
    (s : S ⟶ Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))
    (b : S' ⟶ S)
    {B : AbelianScheme S} (P : Prerequisites.{0}) (W : DualWitness B)
    (lam : B ⟶ W.dual P)

/-- On a test over the new base, the two conditions on an action on the direct pullback of the
abelian scheme are equivalent to the conditions on the transported action on the successive
pullback, with `lam` pulled back in the two corresponding ways. -/
theorem globalCompatibleAction_baseChange_iff (T : Over S')
    (α : 𝔒 →+* CategoryTheory.End ((baseChange ((Over.map b).obj T).hom).obj B)) :
    D.GlobalCompatibleAction C f (((Over.map b).obj T).hom ≫ s) P
        (W.pullback P ((Over.map b).obj T).hom)
        (W.pullbackMap P ((Over.map b).obj T).hom (W.pullback P ((Over.map b).obj T).hom)
          lam) α ↔
      D.GlobalCompatibleAction C f (T.hom ≫ b ≫ s) P
        ((W.pullback P b).pullback P T.hom)
        ((W.pullback P b).pullbackMap P T.hom ((W.pullback P b).pullback P T.hom)
          (W.pullbackMap P b (W.pullback P b) lam))
        ((relativeEndBaseChangeEquiv B b T).toRingHom.comp α) := by
  change D.GlobalCompatibleAction C f ((T.hom ≫ b) ≫ s) P (W.pullback P (T.hom ≫ b))
      (W.pullbackMap P (T.hom ≫ b) (W.pullback P (T.hom ≫ b)) lam) α ↔ _
  rw [Category.assoc]
  exact D.globalCompatibleAction_iso C f (T.hom ≫ b ≫ s) P
    ((W.pullback P b).pullback P T.hom)
    ((W.pullback P b).pullbackMap P T.hom ((W.pullback P b).pullback P T.hom)
      (W.pullbackMap P b (W.pullback P b) lam))
    ((relativeEndBaseChangeEquiv B b T).toRingHom.comp α)
    (W.pullback P (T.hom ≫ b)) (W.pullbackMap P (T.hom ≫ b) (W.pullback P (T.hom ≫ b)) lam) α
    (baseChangeCompIso b T.hom B)
    (fun x => relativeEndBaseChangeEquiv_intertwines B b T (α x))
    (W.pullbackMap_comp P b T.hom (W.pullback P b) (W.pullback P (T.hom ≫ b))
      ((W.pullback P b).pullback P T.hom) lam)

/-- Composition with the ring comparison of `relativeEndBaseChangeEquiv`. -/
private def ringHomBaseChangeEquiv (T : Over S') :
    (𝔒 →+* CategoryTheory.End ((baseChange ((Over.map b).obj T).hom).obj B)) ≃
      (𝔒 →+* CategoryTheory.End ((baseChange T.hom).obj ((baseChange b).obj B))) where
  toFun x := (relativeEndBaseChangeEquiv B b T).toRingHom.comp x
  invFun x := (relativeEndBaseChangeEquiv B b T).symm.toRingHom.comp x
  left_inv x := RingHom.ext fun z => (relativeEndBaseChangeEquiv B b T).symm_apply_apply (x z)
  right_inv x := RingHom.ext fun z => (relativeEndBaseChangeEquiv B b T).apply_symm_apply (x z)

variable [IsLocallyNoetherian S] [IsLocallyNoetherian S']
    (R : Over S) [LocallyOfFiniteType R.hom] [IsSeparated R.hom]
    (e : (locallyNoetherianTestInclusion S).op ⋙
        relativeHomFunctor B.toCommGroupScheme B.toCommGroupScheme ⋙
          forget AddCommGrpCat.{0} ≅
      (locallyNoetherianTestInclusion S).op ⋙ yoneda.obj R)
    (R' : Over S') [LocallyOfFiniteType R'.hom] [IsSeparated R'.hom]
    (e' : (locallyNoetherianTestInclusion S').op ⋙
        relativeHomFunctor ((baseChange b).obj B).toCommGroupScheme
          ((baseChange b).obj B).toCommGroupScheme ⋙ forget AddCommGrpCat.{0} ≅
      (locallyNoetherianTestInclusion S').op ⋙ yoneda.obj R')

local notation "Z" => D.globalRelativeActionLocus C f s P W lam R e
local notation "Z'" => D.globalRelativeActionLocus C f (b ≫ s) P (W.pullback P b)
  (W.pullbackMap P b (W.pullback P b) lam) R' e'

/-- For a locally Noetherian test over `S'`, maps into the pullback along `b : S' ⟶ S` of the
compatible action scheme of `B` correspond to maps into the compatible action scheme of the
pulled-back abelian scheme with the pulled-back homomorphism `lam`: both classify compatible actions
of the Harris order on the pullback of `B` to the test. -/
def globalRelativeActionLocusBaseChangeEquiv (Q : Tests S') :
    (Q.obj ⟶ (Over.pullback b).obj Z) ≃ (Q.obj ⟶ Z') :=
  ((Over.mapPullbackAdj b).homEquiv Q.obj Z).symm.trans
    ((D.globalRelativeActionLocusHomEquiv C f s P W lam R e
        ((locallyNoetherianTestMap b).obj Q)).trans
      (((ringHomBaseChangeEquiv D C b Q.obj).subtypeEquiv
          (fun x => D.globalCompatibleAction_baseChange_iff C f s b P W lam Q.obj x)).trans
        (D.globalRelativeActionLocusHomEquiv C f (b ≫ s) P (W.pullback P b)
          (W.pullbackMap P b (W.pullback P b) lam) R' e' Q).symm))

/-- The correspondence of `globalRelativeActionLocusBaseChangeEquiv` is natural in the test. -/
theorem globalRelativeActionLocusBaseChangeEquiv_comp {Q Q' : Tests S'} (g : Q ⟶ Q')
    (k : Q'.obj ⟶ (Over.pullback b).obj Z) :
    D.globalRelativeActionLocusBaseChangeEquiv C f s b P W lam R e R' e' Q (g.hom ≫ k) =
      g.hom ≫ D.globalRelativeActionLocusBaseChangeEquiv C f s b P W lam R e R' e' Q' k := by
  apply (D.globalRelativeActionLocusHomEquiv C f (b ≫ s) P (W.pullback P b)
    (W.pullbackMap P b (W.pullback P b) lam) R' e' Q).injective
  apply Subtype.ext
  rw [D.globalRelativeActionLocusHomEquiv_comp C f (b ≫ s) P (W.pullback P b)
    (W.pullbackMap P b (W.pullback P b) lam) R' e' Q g]
  simp only [globalRelativeActionLocusBaseChangeEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_naturality_left_symm]
  have h := D.globalRelativeActionLocusHomEquiv_comp C f s P W lam R e
    ((locallyNoetherianTestMap b).obj Q) ((locallyNoetherianTestMap b).map g) (((Over.mapPullbackAdj b).homEquiv Q'.obj Z).symm k)
  change (D.globalRelativeActionLocusHomEquiv C f s P W lam R e
      ((locallyNoetherianTestMap b).obj Q)
      ((Over.map b).map g.hom ≫ ((Over.mapPullbackAdj b).homEquiv Q'.obj Z).symm k)).val =
    _ at h
  apply RingHom.ext
  intro z
  change (relativeEndBaseChangeEquiv B b Q.obj)
      ((D.globalRelativeActionLocusHomEquiv C f s P W lam R e
        ((locallyNoetherianTestMap b).obj Q)
        ((Over.map b).map g.hom ≫ ((Over.mapPullbackAdj b).homEquiv Q'.obj Z).symm k)).val z) =
    relativeEndRestrict ((baseChange b).obj B) g.hom
      ((relativeEndBaseChangeEquiv B b Q'.obj)
        ((D.globalRelativeActionLocusHomEquiv C f s P W lam R e
          ((locallyNoetherianTestMap b).obj Q')
          (((Over.mapPullbackAdj b).homEquiv Q'.obj Z).symm k)).val z))
  rw [h]
  exact relativeEndBaseChangeEquiv_restrict B b g.hom _

instance pullback_globalRelativeActionLocus_isLocallyNoetherian :
    IsLocallyNoetherian ((Over.pullback b).obj Z).left := by
  have : LocallyOfFiniteType ((Over.pullback b).obj Z).hom :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) (Z).hom b inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian ((Over.pullback b).obj Z).hom

/-- **Base change of the compatible action scheme.** The pullback along `b : S' ⟶ S` of the
compatible action scheme of `B` is isomorphic over `S'` to the compatible action scheme of the
pulled-back abelian scheme with the pulled-back homomorphism `lam`, built on any representative of
its relative endomorphisms. -/
def globalRelativeActionLocusBaseChangeIso : (Over.pullback b).obj Z ≅ Z' := by
  let Q₁ : Tests S' := ⟨(Over.pullback b).obj Z, inferInstance⟩
  let Q₂ : Tests S' := ⟨Z', inferInstance⟩
  let Φ := D.globalRelativeActionLocusBaseChangeEquiv C f s b P W lam R e R' e'
  refine
    { hom := Φ Q₁ (𝟙 _)
      inv := (Φ Q₂).symm (𝟙 _)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (Φ Q₁).injective
    have h := D.globalRelativeActionLocusBaseChangeEquiv_comp C f s b P W lam R e R' e'
      (ObjectProperty.homMk (X := Q₁) (Y := Q₂) (Φ Q₁ (𝟙 _))) ((Φ Q₂).symm (𝟙 _))
    change Φ Q₁ (Φ Q₁ (𝟙 _) ≫ (Φ Q₂).symm (𝟙 _)) = Φ Q₁ (𝟙 _) ≫ Φ Q₂ ((Φ Q₂).symm (𝟙 _))
      at h
    rw [h, Equiv.apply_symm_apply, Category.comp_id]
  · have h := D.globalRelativeActionLocusBaseChangeEquiv_comp C f s b P W lam R e R' e'
      (ObjectProperty.homMk (X := Q₂) (Y := Q₁) ((Φ Q₂).symm (𝟙 _))) (𝟙 _)
    change Φ Q₂ ((Φ Q₂).symm (𝟙 _) ≫ 𝟙 _) = (Φ Q₂).symm (𝟙 _) ≫ Φ Q₁ (𝟙 _) at h
    rw [Category.comp_id, Equiv.apply_symm_apply] at h
    exact h.symm

end BaseChange

section Datum

variable {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of ((T₀ : Set (Global.FinitePlace K)).integer K)))
    (P : Prerequisites.{0}) {g d m : ℕ} (a : Datum P S g d m) (hd : 0 < d)

instance cubicGraphEndomorphismRepresentation_locallyOfFiniteType :
    LocallyOfFiniteType (a.cubicGraphEndomorphismRepresentation hd).scheme.hom :=
  (a.cubicGraphEndomorphismRepresentation hd).locallyOfFiniteType

instance cubicGraphEndomorphismRepresentation_isSeparated :
    IsSeparated (a.cubicGraphEndomorphismRepresentation hd).scheme.hom :=
  (a.cubicGraphEndomorphismRepresentation hd).separated

/-- **Quasi-compactness of the compatible action scheme.** For a polarized full finite-level
datum with `0 < d` over a locally Noetherian scheme over the `T₀`-integers, the scheme
of actions of the Harris order compatible with the Rosati involution and satisfying the
determinant condition, built on the cubic-graph representation of the relative endomorphisms,
is quasi-compact over the base. -/
theorem quasiCompact_globalRelativeActionLocus_cubic :
    QuasiCompact (D.globalRelativeActionLocus C f s P a.dualWitness a.polarization
      (a.cubicGraphEndomorphismRepresentation hd).scheme
      (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op
        (a.cubicGraphEndomorphismRepresentation hd).comparison)).hom := by
  let Y := a.cubicGraphEndomorphismRepresentation hd
  let : LocallyOfFiniteType Y.scheme.hom := Y.locallyOfFiniteType
  let : IsSeparated Y.scheme.hom := Y.separated
  apply IsZariskiLocalAtTarget.of_openCover (P := @QuasiCompact) (a.affineCubicFrameCover hd)
  intro i
  let H := a.cubicGraphEndomorphismPieces hd i
  let : IsSeparated H.scheme.hom := H.separated
  let : LocallyOfFiniteType H.scheme.hom := H.locallyOfFiniteType
  have hq := GlobalBoundedAction.quasiCompact_globalRelativeActionLocus D C f P i.ring
    (i.toBase ≫ s) (a.pullback i.toBase) (a.cubicGraphAffineChart hd i).isoCubic H
  let iso := D.globalRelativeActionLocusBaseChangeIso C f s i.toBase P a.dualWitness
    a.polarization Y.scheme
    (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op Y.comparison) H.scheme
    (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion (Spec i.ring)).op
      H.comparisonAllTests)
  change QuasiCompact ((Over.pullback i.toBase).obj (D.globalRelativeActionLocus C f s P
    a.dualWitness a.polarization Y.scheme
    (Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op Y.comparison))).hom
  rw [← Over.w iso.hom]
  exact MorphismProperty.comp_mem _ _ _ inferInstance hq

end Datum

end Langlands.Shimura.CentralSimpleUnitaryData
