/-
Portions adapted from WeilConjectures.TraceFormula.BaseChange.StalkTrace,
copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 as described in licenses/WeilConjectures/LICENSE.
Modified in the Library, 17 December 2026, to retain conjugacy on homology.
-/
import Langlands.Ngo.Counting.CompactFrobeniusModel
import WeilConjectures.TraceFormula.BaseChange.StalkTrace
import WeilConjectures.TraceFormula.StalkFrobeniusOfId

/-! # Conjugacy on the geometric stalk of compact cohomology -/

noncomputable section

open CategoryTheory Endofunctor AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace Langlands.Ngo.Counting.FrobeniusComparison

universe u

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [-instance] ProEtale.ModuleRingedComparison.internalPullMonoidal
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

/-- The endomorphisms correspond under an isomorphism of their objects. -/
def Conjugate {C : Type*} [Category C] {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) : Prop :=
  ∃ e : X ≅ Y, f ≫ e.hom = e.hom ≫ g

namespace Conjugate

variable {C D : Type*} [Category C] [Category D] {X Y Z : C} {f : X ⟶ X} {g : Y ⟶ Y} {h : Z ⟶ Z}

lemma ofEq {t : X ⟶ X} (a : f = t) : Conjugate f t :=
  ⟨Iso.refl _, by simp [a]⟩

lemma symm (a : Conjugate f g) : Conjugate g f := by
  obtain ⟨e, he⟩ := a
  exact ⟨e.symm, by rw [Iso.symm_hom, ← cancel_epi e.hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

lemma trans (a : Conjugate f g) (b : Conjugate g h) : Conjugate f h := by
  obtain ⟨e, he⟩ := a
  obtain ⟨d, hd⟩ := b
  exact ⟨e ≪≫ d, by rw [Iso.trans_hom, ← Category.assoc, he, Category.assoc, hd, Category.assoc]⟩

lemma map (F : C ⥤ D) (a : Conjugate f g) : Conjugate (F.map f) (F.map g) := by
  obtain ⟨e, he⟩ := a
  exact ⟨F.mapIso e, by rw [Functor.mapIso_hom, ← F.map_comp, he, F.map_comp]⟩

lemma conj (e : X ≅ Y) (a : X ⟶ X) : Conjugate (e.inv ≫ a ≫ e.hom) a :=
  ⟨e.symm, by simp⟩

lemma ofIsoAlgebra {M N : IsoAlgebra (𝟭 C)} (e : M ≅ N) : Conjugate M.str.hom N.str.hom :=
  ⟨(IsoAlgebra.forget _).mapIso e, e.hom.hom.h.symm⟩

end Conjugate

section Comparison

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {Ω : Type u} [Field Ω] [Algebra k Ω] [Fact (ringChar Ω).Prime]
  [Fact (ringChar Ω ≠ ℓ)] [IsSepClosed Ω]
  {X : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (N : ℕ) (e : X ≅ X) (σ : Spec (.of Ω) ≅ Spec (.of Ω))
  (hσ : σ.inv = Spec.map (powCardPowRingHom k Ω N)) (x : Spec (.of Ω) ⟶ X.left)
  (hxk : x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
  (hx : x ≫ e.hom.left = σ.hom ≫ x)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

-- Use the coherence identity underlying the local trace comparison in
-- `WeilConjectures.TraceFormula.BaseChange.StalkTrace` before applying the trace.
private theorem stalkComparisonAux (L : WeilBoundedConstructible ℓ e.hom) (j : ℤ)
    (τ : (σ.hom)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ≅ 𝟭 _)
    (hτ : IsGaloisCompatibleFrobeniusIsoAt ℓ X N (upperStarFrobeniusIso ℓ X N) σ hσ x τ) :
    Conjugate (τ.inv.app ((x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
          ((WeilBoundedConstructible.homologyFunctor ℓ e j).obj L).carrier) ≫
        (upperStarComp Λ σ.hom x).inv.app
          ((WeilBoundedConstructible.homologyFunctor ℓ e j).obj L).carrier ≫
        eqToHom (congrArg (fun t : Spec (.of Ω) ⟶ X.left ↦
          (t)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
            ((WeilBoundedConstructible.homologyFunctor ℓ e j).obj L).carrier) hx.symm) ≫
        (upperStarComp Λ x e.hom.left).hom.app
          ((WeilBoundedConstructible.homologyFunctor ℓ e j).obj L).carrier ≫
        (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map
          ((WeilBoundedConstructible.homologyFunctor ℓ e j).obj L).str.hom)
      ((DerivedCategory.homologyFunctor _ j).map
        ((weilStalk ℓ (baseChangeModelFrobenius Ω X N e.hom) (geometricBaseChangePoint x hxk)
          ((geometricBaseChangePoint_comp_modelFrobenius_eq_iff x hxk N e.hom σ hσ).2 hx)).obj
          ((weilGeometricBaseChange Ω ℓ X N e.hom).obj L)).frobenius.hom.hom) := by
  have hW : ((WeilBoundedConstructible.homologyFunctor ℓ e j).obj L).str.hom =
      (leftDerivedUpperStarHomologyIso Λ e.hom.left j).hom.app
          L.carrier.obj ≫
        (DerivedCategory.homologyFunctor _ j).map L.str.hom.hom := by
    have h1 := congrArg Iso.hom (IsoAlgebra.mapOfNatIso_obj_str (weilHomologyComparison ℓ e j) L)
    have h2 := weilHomologyComparisonOfHom_hom_app ℓ j e.hom L.carrier
    exact h1.trans (congrArg (· ≫ _) h2)
  have hc := WeilBoundedConstructible.homologyFunctor_obj_carrier ℓ e j L
  have hT := eqToHom_comp_galois_comp_eqToHom_heq_aux
    (E := fun S ↦ CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ S))
    (fun a ↦ (a)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
    (fun a b ↦ upperStarComp Λ a b) e.hom.left σ.hom x hx
    τ hc _ _ (heq_of_eq hW)
  have hx' := (geometricBaseChangePoint_comp_modelFrobenius_eq_iff x hxk N e.hom σ hσ).2 hx
  have hconj := galoisFrobeniusAux_eq_conj (P := Spec (.of Ω))
    (D := fun S ↦ DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ S)))
    (E := fun S ↦ CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ S))
    (fun a ↦ L((a)^*⟦Profinite.padicAlgClRingObj ℓ⟧))
    (fun a b ↦ leftDerivedUpperStarComp Λ a b)
    (fun a b c M ↦ leftDerivedUpperStarComp_assoc_app _ a b c M)
    (fun a ↦ (a)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
    (fun a b ↦ upperStarComp Λ a b)
    (fun a b c M ↦ upperStarComp_assoc_app_eqToHom _ a b c M)
    (fun S ↦ DerivedCategory.homologyFunctor _ j)
    (fun a ↦ leftDerivedUpperStarHomologyIso Λ a j)
    (fun a b M ↦ leftDerivedUpperStarHomologyIso_comp_hom_app _ a b j M)
    (geometricBaseChangePoint x hxk).left (baseChangeModelFrobenius Ω X N e.hom).left
    (geometricBaseChangeProj X) e.hom.left (frobeniusIterate (overFrobenius X) N).left σ.hom x
    (geometricBaseChangePoint_left_comp_proj x hxk) (left_comp_modelFrobenius_left hx')
    (modelFrobenius_left_comp_proj' X N e.hom) hx
    (comp_comp_frobeniusIterate_overFrobenius_left hσ x)
    (leftDerivedUpperStarFrobeniusIso ℓ X N) (upperStarFrobeniusIso ℓ X N)
    (fun M ↦ leftDerivedUpperStarHomologyIso_hom_app_idIso _ _ (upperStarFrobeniusIso ℓ X N) j M)
    τ hτ L.carrier.obj L.str.hom.hom
  have hF := (congrArg InducedCategory.Hom.hom
    (weilStalk_weilGeometricBaseChange_frobenius_hom ℓ (geometricBaseChangePoint x hxk)
      ((geometricBaseChangePoint_comp_modelFrobenius_eq_iff x hxk N e.hom σ hσ).2 hx) L)).trans
    (modelStalkFrobenius_hom ℓ (geometricBaseChangePoint x hxk) hx' L.carrier L.str.hom)
  refine (Conjugate.conj (eqToIso (congrArg ((x)^*⟦Λ⟧).obj hc)) _).symm.trans ?_
  refine (Conjugate.ofEq (hT.trans hconj)).trans ((Conjugate.conj _ _).trans ?_)
  exact Conjugate.ofEq (congrArg (DerivedCategory.homologyFunctor _ j).map hF).symm

private theorem stalkComparison (L : WeilBoundedConstructible ℓ e.hom) (j : ℤ) :
    Conjugate (((WeilSheaf.stalkFunctor ℓ e σ.hom x hx).obj
        ((WeilBoundedConstructible.homologyFunctor ℓ e j).obj L)).str.hom)
      ((DerivedCategory.homologyFunctor _ j).map
        ((weilStalk ℓ (baseChangeModelFrobenius Ω X N e.hom) (geometricBaseChangePoint x hxk)
          ((geometricBaseChangePoint_comp_modelFrobenius_eq_iff x hxk N e.hom σ hσ).2 hx)).obj
          ((weilGeometricBaseChange Ω ℓ X N e.hom).obj L)).frobenius.hom.hom) := by
  refine (Conjugate.ofEq (stalkFunctor_obj_str_hom ℓ e σ x hx _)).trans ?_
  exact stalkComparisonAux ℓ N e σ hσ x hxk hx L j _
    (isGaloisCompatibleFrobeniusIso_upperStarFrobeniusIso ℓ X N Ω σ hσ x)

end Comparison

section Identity

set_option maxHeartbeats 100000

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Over (Spec (CommRingCat.of k))}
  (e : X ≅ X) (σ : Spec (.of Ω) ≅ Spec (.of Ω)) (x : Spec (.of Ω) ⟶ X.left)
  (hx : x ≫ e.hom.left = σ.hom ≫ x)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private lemma stalk_sections (W : WeilSheaf ℓ e) (hg : e.hom.left = 𝟙 X.left)
    (h : σ.hom ≫ x = x)
    (hw : W.str.hom = eqToHom (congrArg (fun s ↦ (upperStar Λ s).obj W.carrier) hg) ≫
        (upperStarId Λ X.left).hom.app W.carrier) :
    ∃ g : (upperStar Λ x).obj W.carrier ⟶ (upperStar Λ x).obj W.carrier,
      Conjugate ((WeilSheaf.stalkFunctor ℓ e σ.hom x hx).obj W).str.hom g ∧
        ∀ v : 𝟙ₘ ⟶ (upperStar Λ x).obj W.carrier,
          v ≫ g = upperStarSectionMap Λ σ.hom h W.carrier v := by
  have a := stalkFunctor_obj_str_hom ℓ e σ x hx W
  rw [hw] at a
  refine ⟨_, Conjugate.ofEq a, fun v ↦ ?_⟩
  exact comp_stalkFrobeniusOfId_eq_upperStarSectionMap ℓ W.carrier σ.hom x hg hx h _
    (upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit ℓ σ.hom) v

private lemma ofId_sections
    (hx' : x ≫ (Iso.refl X).hom.left = σ.hom ≫ x) (h : σ.hom ≫ x = x)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ X.left)) :
    ∃ g : (upperStar Λ x).obj M ⟶ (upperStar Λ x).obj M,
      Conjugate ((WeilSheaf.stalkFunctor ℓ (Iso.refl X) σ.hom x hx').obj
        (WeilSheaf.ofId ℓ M)).str.hom g ∧
        ∀ v : 𝟙ₘ ⟶ (upperStar Λ x).obj M, v ≫ g = upperStarSectionMap Λ σ.hom h M v := by
  have hw : (WeilSheaf.ofId ℓ (X := X) M).str.hom =
      eqToHom (congrArg (fun s ↦ (upperStar Λ s).obj (WeilSheaf.ofId ℓ (X := X) M).carrier)
        (show (Iso.refl X).hom.left = 𝟙 X.left from rfl)) ≫
        (upperStarId Λ X.left).hom.app (WeilSheaf.ofId ℓ (X := X) M).carrier := by
    rw [WeilSheaf.ofId_str_hom, eqToHom_refl, Category.id_comp]
  have a := stalk_sections ℓ (Iso.refl X) σ x hx' (WeilSheaf.ofId ℓ M) rfl h hw
  have hc : (WeilSheaf.ofId ℓ (X := X) M).carrier = M := rfl
  rw [hc] at a
  exact a

variable [Finite k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Algebra k Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The action on the stalk of an identity structure can be represented by the pullback
of sections of any isomorphic model of its homology sheaf. -/
theorem stalkSectionsComparison (hx' : x ≫ (Iso.refl X).hom.left = σ.hom ≫ x)
    (h : σ.hom ≫ x = x) (hσ : σ.inv = Spec.map (powCardPowRingHom k Ω 1))
    (hxk : x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (A : Dᵇc(X.left)⟦Λ⟧) (i : ℤ)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ X.left)) (e' : (DerivedCategory.homologyFunctor _ i).obj A.obj ≅ M) :
    ∃ g : (upperStar Λ x).obj M ⟶ (upperStar Λ x).obj M,
      Conjugate ((DerivedCategory.homologyFunctor _ i).map
        ((weilStalk ℓ (baseChangeModelFrobenius Ω X 1 (Iso.refl X).hom) (geometricBaseChangePoint x hxk)
          ((geometricBaseChangePoint_comp_modelFrobenius_eq_iff x hxk 1 (Iso.refl X).hom σ hσ).2 hx')).obj
          ((weilGeometricBaseChange Ω ℓ X 1 (Iso.refl _).hom).obj
            (WeilBoundedConstructible.ofId ℓ A))).frobenius.hom.hom) g ∧
      ∀ v : 𝟙ₘ ⟶ (upperStar Λ x).obj M, v ≫ g = upperStarSectionMap Λ σ.hom h M v := by
  have a := stalkComparison ℓ 1 (Iso.refl X) σ hσ x hxk hx' (WeilBoundedConstructible.ofId ℓ A) i
  obtain ⟨g, hg, hv⟩ := ofId_sections ℓ (X := X) σ x hx' h M
  refine ⟨g, a.symm.trans (Conjugate.trans ?_ hg), hv⟩
  exact Conjugate.ofIsoAlgebra ((WeilSheaf.stalkFunctor ℓ (Iso.refl X) σ.hom x hx').mapIso
    (WeilBoundedConstructible.homologyFunctorOfIdIso ℓ i A ≪≫ WeilSheaf.ofIdMapIso ℓ (X := X) e'))

end Identity

section Compact

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

private theorem frobenius_conjugate {K L : WeilBoundedConstructible ℓ (𝟙 X)} (e : K ≅ L) :
    Conjugate K.frobenius.hom.hom L.frobenius.hom.hom :=
  Conjugate.map (ProEtale.boundedConstructible _).ι
    ⟨(IsoAlgebra.forget _).mapIso e, WeilBoundedConstructible.frobenius_hom_naturality e.hom⟩

private theorem unit_operator (Φ : X ⟶ X) [IsFinite Φ.left] [IsUniversalHomeomorphism Φ.left] :
    (compactUnitMap ℓ Φ).hom =
      ((weilCompactCohomology ℓ Φ).obj (WeilBoundedConstructible.unit ℓ Φ)).frobenius.hom.hom :=
  congrArg InducedCategory.Hom.hom
    (WeilBoundedConstructible.compactFrobenius_eq (WeilBoundedConstructible.unit ℓ Φ)).symm

variable [Finite k] [Fact (ringChar (AlgebraicClosure k)).Prime]
  [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]

/-- On homology the compact operator is conjugate to the operator on the
geometrically base changed stalk of the finite-field compact complex. -/
theorem compactHomologyConjugate (i : ℤ) :
    Conjugate ((DerivedCategory.homologyFunctor _ i).map
      (compactUnitMap ℓ (baseChangeModelFrobenius (AlgebraicClosure k) X 1 (Iso.refl X).hom)).hom)
      ((DerivedCategory.homologyFunctor _ i).map
        ((weilStalk ℓ _ _ (pointLift_fixed k)).obj
          ((weilGeometricBaseChange (AlgebraicClosure k) ℓ (point k) 1 (Iso.refl _).hom).obj
            (WeilBoundedConstructible.ofId ℓ (compactUnit ℓ X)))).frobenius.hom.hom) := by
  rw [unit_operator]
  exact Conjugate.map (DerivedCategory.homologyFunctor _ i)
    (frobenius_conjugate ℓ _ (modelComparison ℓ X).some)

end Compact

end Langlands.Ngo.Counting.FrobeniusComparison
