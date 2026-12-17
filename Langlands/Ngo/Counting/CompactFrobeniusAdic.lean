/-
Portions adapted from WeilConjectures.WeilSheaf.GeometricFiberPullbackTrace and
WeilConjectures.WeilSheaf.StalkRationalPoint, copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 as described in licenses/WeilConjectures/LICENSE.
Modified in the Library, 17 December 2026, to retain the intertwiner on the geometric stalk.
-/
import WeilConjectures.ZetaFunction.WeilObjectOfLisseCohomology
import WeilConjectures.WeilSheaf.ConstantGeometricFiberPullback
import WeilConjectures.WeilSheaf.GeometricFiberPullbackTraceFunction
import WeilConjectures.WeilSheaf.StalkRationalPoint
import WeilConjectures.WeilSheaf.ConstantTwistCohomology

/-! # The Galois action on the adic model of compactly supported cohomology -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Obj

namespace Langlands.Ngo.Counting.FrobeniusComparison

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- A linear equivalence carrying `T` to the Frobenius of `M` exists. -/
private def Intertwines {V : WeilCoefficients.{u} ℓ} (T : V ⟶ V)
    (M : FrobeniusModule.{u + 1, 0} (PadicAlgCl ℓ)) : Prop :=
  ∃ b : ((WeilCoefficients.toModuleCat ℓ).obj V) ≃ₗ[PadicAlgCl ℓ] M.carrier,
    ∀ v, b (((WeilCoefficients.toModuleCat ℓ).map T) v) = M.frobeniusEnd (b v)

private theorem intertwines_of_comm {V W : WeilCoefficients.{u} ℓ}
    [FiniteDimensional (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj W)]
    {T : V ⟶ V} (e : V ≅ W) (f : W ≅ W) (h : T ≫ e.hom = e.hom ≫ f.hom) :
    Intertwines T (WeilCoefficients.frobeniusModule W f) := by
  refine ⟨WeilCoefficients.linearEquivOfIso e, fun v ↦ ?_⟩
  change ((WeilCoefficients.toModuleCat ℓ).map e.hom).hom
    (((WeilCoefficients.toModuleCat ℓ).map T).hom v) =
    ((WeilCoefficients.toModuleCat ℓ).map f.hom).hom
      (((WeilCoefficients.toModuleCat ℓ).map e.hom).hom v)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, h]

private theorem Intertwines.trans {V : WeilCoefficients.{u} ℓ} {T : V ⟶ V}
    {M N : FrobeniusModule.{u + 1, 0} (PadicAlgCl ℓ)} (h : Intertwines T M)
    (c : M.Equiv N) : Intertwines T N := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b.trans c.toLinearEquiv, fun v ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hb]
  exact c.map_frobenius _

private theorem intertwines_stalk {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (F : WeilSheaf k ℓ X)
    (s : Spec (.of (AlgebraicClosure k)) ⟶ (X ↘ Spec (.of k)).geometricFiber)
    (hs : s ≫ ((X ↘ Spec (.of k)).geometricGaloisFrobenius ^ 1).asIso.hom =
      (specGeometricFrobenius k ^ 1).asIso.hom ≫ s)
    {V : WeilCoefficients.{u} ℓ} {T : V ⟶ V} (g : V ≅ F.stalkObj s)
    (comm : T ≫ g.hom = g.hom ≫ globalSectionsTransport _ hs.symm (F.frobeniusPowStr 1)) :
    Intertwines T (F.stalkAt s 1 hs) := by
  have := F.finiteDimensional_stalkObj s
  refine intertwines_of_comm g ((F.stalkObjSpecFrobeniusPowIso 1 s).symm ≪≫
    eqToIso (congrArg F.stalkObj hs.symm) ≪≫ F.stalkObjFrobeniusPowIso 1 s) ?_
  rw [WeilSheaf.stalkAt_frobenius_hom_eq_globalSectionsTransport F s 1 hs]
  exact comm

/-- Transport along an identification with a geometric pullback intertwines Galois
on the model stalk with the Weil operator on the geometric stalk. -/
private theorem galois_stalk_of_iso {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (F : WeilSheaf k ℓ X) {H : AdicSheaf ℓ X}
    (e : F.obj.carrier.X ≅
      ((X ↘ Spec (.of k)).geometricFiberProj)^*[WeilCoefficients.{u} ℓ].obj H.X)
    (hF : F.frobeniusStr ≫ e.hom =
      ((X ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.hom)^*[WeilCoefficients.{u} ℓ].map
        e.hom ≫ upperStarInvariantHom (WeilCoefficients.{u} ℓ) _
          (Scheme.Hom.geometricGaloisFrobenius_hom_comp_geometricFiberProj _) H.X)
    (s : Spec (.of (AlgebraicClosure k)) ⟶ (X ↘ Spec (.of k)).geometricFiber)
    (hs : s ≫ ((X ↘ Spec (.of k)).geometricGaloisFrobenius ^ 1).asIso.hom =
      (specGeometricFrobenius k ^ 1).asIso.hom ≫ s)
    {x : Spec (.of (AlgebraicClosure k)) ⟶ X}
    (hx : s ≫ (X ↘ Spec (.of k)).geometricFiberProj = x)
    (h : (geometricFrobeniusField k).hom ≫ x = x) :
    Intertwines (galoisGlobalSections (geometricFrobeniusField k).hom x h H)
      (F.stalkAt s 1 hs) := by
  subst x
  have hστ := specGeometricFrobenius_pow_hom_eq_geometricFrobeniusField_pow_hom k 1
  rw [Iso.pow_one] at hστ
  have hY := h.trans (Category.comp_id _).symm
  have hc := (Scheme.Hom.geometricGaloisFrobenius_pow_hom_comp_geometricFiberProj
    (X ↘ Spec (.of k)) 1).trans (Category.comp_id _).symm
  have comm := globalSectionsTransport_comm_of_upperStar (WeilCoefficients.{u} ℓ)
    (X ↘ Spec (.of k)).geometricFiberProj
    ((X ↘ Spec (.of k)).geometricGaloisFrobenius ^ 1).asIso.hom (𝟙 X) hc
    ((ProEtale.upperStarId (WeilCoefficients.{u} ℓ) X).hom.app H.X)
    (F.frobeniusPowStr 1) e.inv
    (WeilSheaf.upperStarComp_hom_app_comp_map_inv_comp_frobeniusPowStr F e hF 1
      le_rfl hc) (hστ ▸ hs.symm) hY
  let g := globalSectionsTransport (WeilCoefficients.{u} ℓ) (τ := (Iso.refl _).hom)
    (Category.id_comp (s ≫ (X ↘ Spec (.of k)).geometricFiberProj)) e.inv
  have : IsIso g := isIso_globalSectionsTransport _ (Iso.refl _) _ _
  refine intertwines_stalk F s hs (asIso g) ?_
  rw [globalSectionsTransport_congr_left _ _ hστ]
  refine Eq.trans ?_ comm
  rw [globalSectionsTransport_upperStarId_hom_app _ hY h, galoisGlobalSections_eq]
  rfl

/-- Over the point the second projection is an isomorphism, so the above
intertwiner identifies the Galois action with Frobenius on global sections. -/
private theorem galois_globalSections {H : AdicSheaf ℓ (Spec (.of k))}
    (hH : IsAdicLisseSheaf H) :
    let x := specAlgebraicClosure k
    let F := WeilSheaf.geometricFiberPullback (k₀ := k) hH
    Intertwines (galoisGlobalSections (geometricFrobeniusField k).hom x
      (geometricFrobeniusField_hom_comp_specAlgebraicClosure k) H) F.globalSections := by
  intro x F
  let a := (Spec (.of k) ↘ Spec (.of k))
  let p := a.geometricFiberToAlgebraicClosure
  have : IsIso p := by
    change IsIso (pullback.snd (𝟙 _) (Scheme.specAlgebraicClosure k).hom)
    infer_instance
  let s := inv p
  have hs : s ≫ (a.geometricGaloisFrobenius ^ 1).asIso.hom =
      (specGeometricFrobenius k ^ 1).asIso.hom ≫ s := by
    rw [pow_one, pow_one, ← cancel_mono p, Category.assoc, Category.assoc]
    rw [Scheme.Hom.geometricGaloisFrobenius_hom_comp_geometricFiberToAlgebraicClosure,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id]
  have hx : s ≫ a.geometricFiberProj = x := by
    have proj : a.geometricFiberProj = p ≫ x :=
      (Category.comp_id _).symm.trans a.geometricFiber_condition
    rw [proj, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have b := galois_stalk_of_iso F (H := H)
    ((AdicSheaf.forget _).mapIso (WeilSheaf.geometricFiberPullbackObjCarrierIso hH))
    (WeilSheaf.frobeniusStr_comp_forget_map_eq _ _
      (WeilSheaf.geometricFiberPullback_str_hom_comp_carrierIso_hom hH))
    s hs hx (geometricFrobeniusField_hom_comp_specAlgebraicClosure k)
  obtain ⟨c⟩ := F.nonempty_equiv_globalSections_stalkAt s hs
  exact b.trans c.symm

/-- The Galois action on the sections of the adic model of `H_c^i` corresponds
to the geometric Frobenius endomorphism of the constant Weil sheaf's `H_c^i`. -/
theorem adic_globalSections_comparison {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))]
    (hU : IsAdicLisseSheaf (AdicSheaf.unit ℓ X)) (i : ℤ) :
    let A := WeilComplex.lowerShriekHomologyAdicOfLisse (k₀ := k) hU i
    let x := specAlgebraicClosure k
    let H := (WeilSheaf.adicConstant k ℓ X).compactlySupportedCohomology i
    ∃ b : ((WeilCoefficients.toModuleCat ℓ).obj
      ((Sheaf.Γ _ _).obj ((x)^*ᵃ[ℓ].obj A).X)) ≃ₗ[PadicAlgCl ℓ] H.carrier,
      ∀ v, b (((WeilCoefficients.toModuleCat ℓ).map
        (galoisGlobalSections (geometricFrobeniusField k).hom x
          (geometricFrobeniusField_hom_comp_specAlgebraicClosure k) A)) v) =
          H.frobeniusEnd (b v) := by
  intro A x H
  let u : WeilSheaf.adicConstant k ℓ X ≅ WeilSheaf.geometricFiberPullback (k₀ := k) hU :=
    ObjectProperty.isoMk _
      (ProEtaleWeilSheaf.adicConstantIsoGeometricFiberPullbackUnit k ℓ X)
  let e := (WeilComplex.homologySheaf i).mapIso
    ((WeilComplex.derivedLowerShriek k ℓ (X ↘ Spec (.of k))).mapIso
      (WeilSheaf.toComplex.mapIso u)) ≪≫
    WeilComplex.homologySheafDerivedLowerShriekGeometricFiberPullbackIso (k₀ := k) hU i
  let c := WeilSheaf.globalSectionsEquivOfIso e.symm
  have b := galois_globalSections (H := A)
    (WeilComplex.isAdicLisseSheaf_lowerShriekHomologyAdicOfLisse hU i)
  exact Intertwines.trans b c

end Langlands.Ngo.Counting.FrobeniusComparison
