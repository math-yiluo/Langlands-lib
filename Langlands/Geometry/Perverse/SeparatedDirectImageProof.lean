import Langlands.Geometry.Perverse.SeparatedDirectImage
import Langlands.Geometry.Perverse.ImmersionSupportProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStarDeligne
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.WeaklyEtale
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleOpenCover
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionLowerStarFullyFaithful
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ClosedImmersionFullyFaithful

/-! # Locality of constructible direct image and the immersion adjunction -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem affineCoverFin (X : Scheme.{u}) [CompactSpace X] :
    ∃ (n : ℕ) (U : Fin n → X.Opens), (∀ x : X, ∃ i, x ∈ U i) ∧ ∀ i, IsAffineOpen (U i) := by
  obtain ⟨s, hs, he⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact (Set.univ : Set X) ∧ IsOpen (Set.univ : Set X) from
      ⟨isCompact_univ, isOpen_univ⟩)
  let := hs.fintype
  let e := Fintype.equivFin s
  refine ⟨_, fun i ↦ (e.symm i).val.val, fun x ↦ ?_, fun i ↦ (e.symm i).val.property⟩
  obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (he ▸ Set.mem_univ x : x ∈ ⋃ i ∈ s, (i.val : Set X))
  refine ⟨e ⟨U, hU⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hx

section Finiteness

variable (hne : ringChar k ≠ ℓ) (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]

include hne a in
private theorem pushStable_separated_base [IsSeparated a] : PushStable ℓ f := by
  have : Fact (ringChar k ≠ ℓ) := ⟨hne⟩
  have : LocallyOfFiniteType (Over.mk a).hom := ‹LocallyOfFiniteType a›
  have : QuasiCompact (Over.mk a).hom := ‹QuasiCompact a›
  have : IsSeparated (Over.mk a).hom := ‹IsSeparated a›
  have : LocallyOfFiniteType (Over.mk (f ≫ a)).hom := inferInstanceAs (LocallyOfFiniteType (f ≫ a))
  have : QuasiCompact (Over.mk (f ≫ a)).hom := inferInstanceAs (QuasiCompact (f ≫ a))
  have : IsSeparated (Over.mk (f ≫ a)).hom := inferInstanceAs (IsSeparated (f ≫ a))
  let p : Over.mk (f ≫ a) ⟶ Over.mk a := Over.homMk f rfl
  exact boundedConstructible_rightDerivedLowerStar_obj_of_ringChar_ne ℓ p

include hne a in
/-- Localize on the target and apply the separated-scheme direct image theorem. -/
theorem pushStable_of_separated : PushStable ℓ f := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  obtain ⟨n, U, hU, hA⟩ := affineCoverFin X
  intro K
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  refine boundedConstructible_of_openCover Λ U hU _ fun i ↦ ?_
  let j := (U i).ι
  have : IsAffine (U i).toScheme := hA i
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let p := pullback.snd f j
  let g := pullback.fst f j
  have hL := pushStable_separated_base ℓ hne (j ≫ a) p ((pull ℓ g).obj K)
  have sq := IsPullback.of_hasPullback f j
  have : IsIso (baseChangeMap Λ sq.toCommSq) := isIso_baseChangeMap_of_weaklyEtale Λ sq
  exact (ProEtale.boundedConstructible _).prop_of_iso
    (asIso ((baseChangeMap Λ sq.toCommSq).app K.obj)).symm hL

end Finiteness

variable (f : Y ⟶ X) (h : PushStable ℓ f)

/-- Direct image along an immersion preserves the lower bound by adjunction. -/
theorem ge_push [IsImmersion f] (K : Db ℓ Y) (n : ℤ) (hK : ge ℓ Y n K) :
    ge ℓ X n ((push ℓ f h).obj K) := by
  intro A hA g
  apply ((pullPush ℓ f h).homEquiv A K).symm.injective
  exact (hK _ (le_pull ℓ f A _ hA) _).trans (hK _ (le_pull ℓ f A _ hA) _).symm

private theorem isoCounitRestrict {C D C' D' : Type*}
    [Category* C] [Category* D] [Category* C'] [Category* D']
    {iC : C ⥤ C'} {iD : D ⥤ D'} {L' : C' ⥤ D'} {R' : D' ⥤ C'}
    (adj : L' ⊣ R') (hiC : iC.FullyFaithful) (hiD : iD.FullyFaithful)
    {L : C ⥤ D} {R : D ⥤ C} (e : iC ⋙ L' ≅ L ⋙ iD) (e' : iD ⋙ R' ≅ R ⋙ iC)
    [IsIso adj.counit] : IsIso (adj.restrictFullyFaithful hiC hiD e e').counit := by
  have := hiD.full
  have := hiD.faithful
  have (K : D) : IsIso ((adj.restrictFullyFaithful hiC hiD e e').counit.app K) := by
    have : IsIso (iD.map ((adj.restrictFullyFaithful hiC hiD e e').counit.app K)) := by
      rw [Adjunction.map_restrictFullyFaithful_counit_app]
      infer_instance
    exact isIso_of_reflects_iso _ iD
  exact NatIso.isIso_of_isIso_app _

/-- Fully faithful direct image for open and closed immersions. -/
theorem isIso_pullPush_counit (hf : IsOpenImmersion f ∨ IsClosedImmersion f) :
    IsIso (pullPush ℓ f h).counit := by
  have : IsIso (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) f).counit := by
    rcases hf with h | h <;> infer_instance
  exact isoCounitRestrict (L := pull ℓ f) (R := push ℓ f h)
    (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) f)
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)

theorem separatedDirectImage : SeparatedDirectImageStatement.{u} := by
  intro k _ ℓ _ hne X Y a _ _ f _ _ _
  have h := pushStable_of_separated ℓ hne a f
  exact ⟨h, fun _ ↦ ge_push ℓ f h, isIso_pullPush_counit ℓ f h⟩

end Langlands.Geometry.Perverse
