import Langlands.Correspondence.Laumon.PointStalkActionTransfer
import Langlands.Correspondence.Laumon.LocalTameFourier
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisAction
import WeilConjectures.TraceFormula.Specialization.GenericDivisorShift
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection

/-!
# Nearby stalks on the identity chart from the generic restriction

On the identity chart of an end trait `S` with punctured end trait `j : η ⟶ S`, the nearby cycles
of a complex depend only on its restriction to `η`. For a complex `B` on `S` and an isomorphism
`c : j^* B ≅ C[1]` with the shift of a complex `C` on `η`, the stalk cohomology in degree `-1` of
the nearby cycles of `B` at the lift of the closed point, with the arithmetic Galois action
induced by `nearbyCyclesAction`, is isomorphic to the generic stalk `endGenericStalk` of `C`, the
stalk cohomology in degree `0` of the nearby cycles of `j_! C`
(`nearbyStalk_isEquivariantlyIsomorphic_genericStalk`).

The isomorphism is the composite of three isomorphisms of point stalk cohomology:

* the nearby cycles of the map `extensionShiftMap : (j_! C)[1] ⟶ B` (formed from `c` and the
  counit of `j_! ⊣ j^*`), which are invertible since `j^*` of this map is invertible and the
  generic fibre of the nearby-cycles model maps to `S` through `j`;
* the commutation `chartNearbyCyclesShiftIso` of the nearby cycles with the shift;
* the shift isomorphism `pointStalkCohomologyShiftIso` from degree `-1` of `(Ψ j_! C)[1]` to
  degree `0` of `Ψ j_! C`.

Each step intertwines the actions: the first by `nearbyCyclesAction_naturality`, the second by
`nearbyCyclesAction_shift` proved here, and the third by
`pointStalkCohomologyShiftIso_hom_comm_shiftedActionMaps`. The action `rationalNearbyStalkAction`
used for `endGenericStalk` agrees with the stalk action of the nearby cycles as a complex on the
special fibre (`rationalNearbyStalkAction_eq_rationalPointStalkAction`).

The abstract lemmas `semilinear_shift_aux` and `stalkAction_heq_aux` take the objects and maps of
their conclusions as separate arguments, related to the functors by equalities, so that they
apply to the forms in which the concrete nearby-cycle maps are written.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section AbstractShift

/-- Shift compatibility of maps of the form `α_Q ≫ Ψ(κ⁻¹_B)`. Let `α : Ψ ⋙ S ⟶ G ⋙ Ψ` and
`κ : P ≅ P ⋙ G` be compatible with the shifts. For `B` and its shift `B[n]`, the maps
`act₁ : S(Ψ(P B)) ⟶ Ψ(P B)` and `act₂ : S(Ψ(P B[n])) ⟶ Ψ(P B[n])` of this form are
intertwined by the shift compatibility `e` of `P ⋙ Ψ`. The objects `P B`, `Ψ(P B)` and the maps
are separate arguments, related to `P` and `Ψ` by equalities, so that the lemma can be applied to
the forms in which concrete maps are written. -/
theorem semilinear_shift_aux {𝒳 𝒢 𝒮 : Type*} [Category 𝒳] [Category 𝒢] [Category 𝒮]
    [HasShift 𝒳 ℤ] [HasShift 𝒢 ℤ] [HasShift 𝒮 ℤ]
    (P : 𝒳 ⥤ 𝒢) (Ψ : 𝒢 ⥤ 𝒮) (G : 𝒢 ⥤ 𝒢) (S : 𝒮 ⥤ 𝒮)
    [P.CommShift ℤ] [Ψ.CommShift ℤ] [G.CommShift ℤ] [S.CommShift ℤ]
    (α : Ψ ⋙ S ⟶ G ⋙ Ψ) [NatTrans.CommShift α ℤ] (κ : P ≅ P ⋙ G)
    [NatTrans.CommShift κ.hom ℤ] (B : 𝒳) (n : ℤ)
    (Q₁ Q₂ : 𝒢) (hQ₁ : P.obj B = Q₁) (hQ₂ : P.obj (B⟦n⟧) = Q₂)
    (R₁ R₂ : 𝒮) (hR₁ : Ψ.obj Q₁ = R₁) (hR₂ : Ψ.obj Q₂ = R₂)
    (c₁ : G.obj Q₁ ⟶ Q₁) (c₂ : G.obj Q₂ ⟶ Q₂)
    (hc₁ : HEq c₁ (κ.inv.app B)) (hc₂ : HEq c₂ (κ.inv.app (B⟦n⟧)))
    (act₁ : S.obj R₁ ⟶ R₁) (act₂ : S.obj R₂ ⟶ R₂)
    (hact₁ : HEq act₁ (CategoryStruct.comp (X := S.obj (Ψ.obj Q₁))
      (Y := Ψ.obj (G.obj Q₁)) (Z := Ψ.obj Q₁) (α.app Q₁) (Ψ.map c₁)))
    (hact₂ : HEq act₂ (CategoryStruct.comp (X := S.obj (Ψ.obj Q₂))
      (Y := Ψ.obj (G.obj Q₂)) (Z := Ψ.obj Q₂) (α.app Q₂) (Ψ.map c₂)))
    (e : R₂ ≅ R₁⟦n⟧) (he : HEq e.hom (((P ⋙ Ψ).commShiftIso n).hom.app B)) :
    act₂ ≫ e.hom = S.map e.hom ≫ (S.commShiftIso n).hom.app R₁ ≫ act₁⟦n⟧' := by
  subst hQ₁ hQ₂ hR₁ hR₂
  obtain rfl := eq_of_heq hc₁
  obtain rfl := eq_of_heq hc₂
  obtain rfl := eq_of_heq hact₁
  obtain rfl := eq_of_heq hact₂
  obtain rfl : e = ((P ⋙ Ψ).commShiftIso n).app B := Iso.ext (eq_of_heq he)
  let τ : (P ⋙ Ψ) ⋙ S ⟶ P ⋙ Ψ := (Functor.associator P Ψ S).hom ≫
    Functor.whiskerLeft P α ≫ (Functor.associator P G Ψ).inv ≫ Functor.whiskerRight κ.inv Ψ
  have : NatTrans.CommShift τ ℤ := by dsimp only [τ]; infer_instance
  have hτ : ∀ B, α.app (P.obj B) ≫ Ψ.map (κ.inv.app B) = τ.app B := fun B => by
    simp [τ]
  have h := (NatTrans.shift_app_comm τ n B).symm
  rw [Functor.commShiftIso_comp_hom_app (P ⋙ Ψ) S n B, Category.assoc] at h
  simp only [hτ, Iso.app_hom]
  exact h

end AbstractShift

section NearbyShift

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The nearby cycles of the chart commute with the shifts: the shift compatibility of the
composite of the pullback `B ↦ B^nr` with `Ψ`. -/
def chartNearbyCyclesShiftIso
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (n : ℤ) :
    chartNearbyCycles Λ ι f (B⟦n⟧) ≅ (chartNearbyCycles Λ ι f B) ⟦n⟧ :=
  ((L((strictChartProjection ι f)^*⟦Λ⟧) ⋙ (traitNearbyModel ι f).nearbyCycles Λ).commShiftIso
    n).app B

set_option maxRecDepth 20000 in
/-- The hom of `chartNearbyCyclesShiftIso`, heterogeneously equal to the component of the shift
compatibility of the composite functor, in the form taken by `semilinear_shift_aux`. -/
theorem chartNearbyCyclesShiftIso_hom_heq
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (n : ℤ) :
    HEq (chartNearbyCyclesShiftIso Λ (ι := ι) f B n).hom
      (((L((strictChartProjection ι f)^*⟦Λ⟧) ⋙ (traitNearbyModel ι f).nearbyCycles Λ).commShiftIso
        n).hom.app B) := by
  unfold chartNearbyCyclesShiftIso; exact HEq.rfl

/-- **Shift compatibility of the Galois action on nearby cycles**: the shift compatibility of the
nearby cycles carries the action on `Ψ(B[n]^nr)` to the shifted action on `Ψ(B^nr)[n]`. -/
theorem nearbyCyclesAction_shift
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (n : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    nearbyCyclesAction Λ f (B⟦n⟧) σ hσ ≫ (chartNearbyCyclesShiftIso Λ f B n).hom =
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (chartNearbyCyclesShiftIso Λ f B n).hom ≫
        shiftedActionMaps Λ (chartNearbyCycles Λ ι f B) (nearbyCyclesAction Λ f B) n σ hσ :=
  semilinear_shift_aux L((strictChartProjection ι f)^*⟦Λ⟧)
    ((traitNearbyModel ι f).nearbyCycles Λ) L((strictChartGalois f σ hσ)^*⟦Λ⟧)
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
    ((traitNearbyModelGalois f σ hσ).pullbackExchange Λ)
    (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (ι := ι) (f := f) σ hσ)) B n
    (strictChartPullback Λ ι f B) (strictChartPullback Λ ι f (B⟦n⟧)) rfl rfl
    (chartNearbyCycles Λ ι f B) (chartNearbyCycles Λ ι f (B⟦n⟧)) rfl rfl
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app (B⟦n⟧)) HEq.rfl HEq.rfl
    (nearbyCyclesAction Λ f B σ hσ) (nearbyCyclesAction Λ f (B⟦n⟧) σ hσ) HEq.rfl HEq.rfl
    (chartNearbyCyclesShiftIso Λ f B n) (chartNearbyCyclesShiftIso_hom_heq Λ f B n)

end NearbyShift

section Bridge

/-- Two actions `R(adj.homEquiv (cT_S ≫ LT(ε_St) ≫ T))` formed from equal objects and
heterogeneously equal semilinear transports `T` are heterogeneously equal. The objects, the
intermediate maps and the actions are separate arguments, related by equalities, so that the
lemma applies to the forms in which the two concrete actions are written. -/
theorem stalkAction_heq_aux {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) (R : 𝒞 ⥤ ℰ) {LT : 𝒟 ⥤ 𝒟} (cT : F ≅ F ⋙ LT)
    (S₁ S₂ : 𝒞) (St₁ St₂ : 𝒟) (hS₁ : G.obj St₁ = S₁) (hS₂ : G.obj St₂ = S₂) (hSt : St₁ = St₂)
    (T₁ : LT.obj St₁ ⟶ St₁) (T₂ : LT.obj St₂ ⟶ St₂) (hT : HEq T₁ T₂)
    (m₁ : LT.obj (F.obj S₁) ⟶ St₁) (m₂ : LT.obj (F.obj S₂) ⟶ St₂)
    (hm₁ : HEq m₁ (LT.map (adj.counit.app St₁) ≫ T₁))
    (hm₂ : HEq m₂ (LT.map (adj.counit.app St₂) ≫ T₂))
    (g₁ : S₁ ⟶ S₁) (g₂ : S₂ ⟶ S₂)
    (hg₁ : HEq g₁ (adj.homEquiv S₁ St₁ (cT.hom.app S₁ ≫ m₁)))
    (hg₂ : HEq g₂ (adj.homEquiv S₂ St₂ (cT.hom.app S₂ ≫ m₂)))
    (a₁ : R.obj S₁ ⟶ R.obj S₁) (a₂ : R.obj S₂ ⟶ R.obj S₂) (ha₁ : a₁ = R.map g₁)
    (ha₂ : a₂ = R.map g₂) : HEq a₁ a₂ := by
  subst hS₁ hS₂ hSt ha₁ ha₂
  obtain rfl := eq_of_heq hT
  obtain rfl := eq_of_heq hm₁
  obtain rfl := eq_of_heq hm₂
  obtain rfl := eq_of_heq hg₁
  obtain rfl := eq_of_heq hg₂
  rfl

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section General

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

/-- The arithmetic action on the stalk of the nearby cycles is the stalk action of the nearby
cycles, as a complex on the special fibre, with the Galois action on the nearby cycles. -/
theorem arithmeticNearbyStalkAction_eq_pointStalkAction
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    arithmeticNearbyStalkAction Λ B x σ hσ τ hx =
      pointStalkAction Λ f (chartNearbyCycles Λ ι f B) (nearbyCyclesAction Λ f B) x σ hσ τ hx :=
  eq_of_heq (stalkAction_heq_aux (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ))))
    (arithmeticNearbyStalkSections Λ B x)
    (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B)))
    (arithmeticNearbyStalk Λ B x) (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B)) rfl rfl rfl
    (arithmeticNearbyStalkTransport Λ B x σ hσ τ hx)
    (pointStalkSemilinearTransport Λ (chartNearbyCycles Λ ι f B) (nearbyCyclesAction Λ f B) x σ
      hσ τ hx) HEq.rfl
    (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (arithmeticNearbyStalk Λ B x)) ≫
      arithmeticNearbyStalkTransport Λ B x σ hσ τ hx)
    (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
          (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B))) ≫
      pointStalkSemilinearTransport Λ (chartNearbyCycles Λ ι f B) (nearbyCyclesAction Λ f B) x σ
        hσ τ hx)
    HEq.rfl HEq.rfl
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (arithmeticNearbyStalkSections Λ B x) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (arithmeticNearbyStalk Λ B x)) ≫
        arithmeticNearbyStalkTransport Λ B x σ hσ τ hx))
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B))) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B))) ≫
        pointStalkSemilinearTransport Λ (chartNearbyCycles Λ ι f B) (nearbyCyclesAction Λ f B) x σ
          hσ τ hx))
    HEq.rfl HEq.rfl
    (arithmeticNearbyStalkAction Λ B x σ hσ τ hx)
    (pointStalkAction Λ f (chartNearbyCycles Λ ι f B) (nearbyCyclesAction Λ f B) x σ hσ τ hx)
    rfl (pointStalkAction_eq_transport Λ _ _ x σ hσ τ hx))

end General

section Rational

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}

/-- The arithmetic action on the stalk of the nearby cycles at the lift of a rational special
point is the rational stalk action of the nearby cycles with the Galois action on them. -/
theorem rationalNearbyStalkAction_eq_rationalPointStalkAction
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k)) :
    rationalNearbyStalkAction Λ B x₀ hx₀ σ =
      rationalPointStalkAction Λ (chartNearbyCycles Λ (endStrictRingHom k) f B)
        (nearbyCyclesAction Λ f B) x₀ hx₀ σ :=
  arithmeticNearbyStalkAction_eq_pointStalkAction Λ B _ σ _ _ _

end Rational

end Bridge

/-- Endomorphisms intertwined along three isomorphisms `e₁ : M₂ ≅ M₁`, `e₂ : M₂ ≅ M₃` and
`e₃ : M₃ ≅ M₄` are intertwined by `e₁⁻¹ ≫ e₂ ≫ e₃`. -/
theorem iso_chain_hom_comm {𝒞 : Type*} [Category 𝒞] {M₁ M₂ M₃ M₄ : 𝒞} (a₁ : M₁ ⟶ M₁)
    (a₂ : M₂ ⟶ M₂) (a₃ : M₃ ⟶ M₃) (a₄ : M₄ ⟶ M₄) (e₁ : M₂ ≅ M₁) (e₂ : M₂ ≅ M₃) (e₃ : M₃ ≅ M₄)
    (h₁ : a₂ ≫ e₁.hom = e₁.hom ≫ a₁) (h₂ : a₂ ≫ e₂.hom = e₂.hom ≫ a₃)
    (h₃ : a₃ ≫ e₃.hom = e₃.hom ≫ a₄) :
    a₁ ≫ (e₁.symm ≪≫ e₂ ≪≫ e₃).hom = (e₁.symm ≪≫ e₂ ≪≫ e₃).hom ≫ a₄ := by
  have h₁' : a₁ ≫ e₁.inv = e₁.inv ≫ a₂ := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, reassoc_of% h₁', reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- A map is inverted by `H` if and only if it is inverted by `F` followed by `G`, for an
isomorphism `H ≅ F ⋙ G`. Stated with `G.map (F.map g)` so that it applies to concrete
composites without unfolding `F ⋙ G`. -/
theorem isIso_map_iff_of_iso_comp {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ ℰ} {H : 𝒞 ⥤ ℰ} (e : H ≅ F ⋙ G) {X Y : 𝒞} (g : X ⟶ Y) :
    IsIso (H.map g) ↔ IsIso (G.map (F.map g)) :=
  NatIso.isIso_map_iff e g

section IdentityChart

variable (k : Type u) [Field k]

/-- The generic point of the strict target trait lies over the generic point of the end
trait. -/
theorem strictTraitGenericPoint_comp_endStrictRingHom (e : FourierEnd) :
    strictTraitGenericPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) =
      endStrictGenericPoint k e ≫ puncturedEndToTrait k e := by
  simp only [strictTraitGenericPoint, endStrictGenericPoint, puncturedEndToTrait,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The map from the generic fibre `X_η̄` of the nearby-cycles model of the identity chart of an
end trait to the punctured end trait. -/
def identityChartGenericMap (e : FourierEnd) :
    (traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))).generic ⟶
      puncturedEnd k e :=
  pullback.fst (strictChartGenericPoint (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
    strictChartGenericPoint (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) ≫
    endStrictGenericPoint k e

/-- On the identity chart of an end trait, the generic fibre of the nearby-cycles model maps to
the end trait through its generic point. -/
theorem traitNearbyModel_ε_comp_projection (e : FourierEnd) :
    (traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))).ε ≫
        strictChartProjection (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) =
      identityChartGenericMap k e ≫ puncturedEndToTrait k e := by
  have h₁ : strictChartProjection (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) =
      strictChartStructure (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) ≫
        Spec.map (CommRingCat.ofHom (endStrictRingHom k)) :=
    (Category.comp_id _).symm.trans pullback.condition
  have key : (pullback.fst (strictChartGenericPoint (endStrictRingHom k)
        (𝟙 (Spec (.of (endRing k)))))
          (Spec.map (CommRingCat.ofHom
            (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
        pullback.fst (strictChartStructure (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))))
          (strictTraitGenericPoint k)) ≫
        strictChartProjection (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) =
      (pullback.fst (strictChartGenericPoint (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))))
          (Spec.map (CommRingCat.ofHom
            (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
        strictChartGenericPoint (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) ≫
        endStrictGenericPoint k e) ≫ puncturedEndToTrait k e := by
    rw [h₁]
    simp only [Category.assoc]
    rw [pullback.condition_assoc, strictTraitGenericPoint_comp_endStrictRingHom k e]
  exact key

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- On the identity chart of an end trait, the nearby cycles of the pullback to the strict chart
invert every map that becomes invertible on the punctured end trait. -/
theorem isIso_identityChartNearbyCycles_map (e : FourierEnd)
    {B B' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k)))))} (g : B ⟶ B')
    [IsIso (L((puncturedEndToTrait k e)^*⟦Λ⟧).map g)] :
    IsIso (((traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))).nearbyCycles
      Λ).map (L((strictChartProjection (endStrictRingHom k)
        (𝟙 (Spec (.of (endRing k)))))^*⟦Λ⟧).map g)) := by
  have h₁ : IsIso (L((identityChartGenericMap k e ≫ puncturedEndToTrait k e)^*⟦Λ⟧).map g) :=
    (isIso_map_iff_of_iso_comp
      (leftDerivedUpperStarComp Λ (identityChartGenericMap k e) (puncturedEndToTrait k e)) g).2
      (Functor.map_isIso L((identityChartGenericMap k e)^*⟦Λ⟧)
        (L((puncturedEndToTrait k e)^*⟦Λ⟧).map g))
  have h₃ : IsIso (L(((traitNearbyModel (endStrictRingHom k)
      (𝟙 (Spec (.of (endRing k))))).ε)^*⟦Λ⟧).map
      (L((strictChartProjection (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))))^*⟦Λ⟧).map g)) :=
    (isIso_map_iff_of_iso_comp
      (leftDerivedUpperStarCompOfEq Λ (traitNearbyModel_ε_comp_projection k e)) g).1 h₁
  exact Functor.map_isIso _ (R(((traitNearbyModel (endStrictRingHom k)
    (𝟙 (Spec (.of (endRing k))))).j)_*⟦Λ⟧).map _)

/-- The map `(j_! C)[1] ⟶ B` obtained from an isomorphism `c : j^* B ≅ C[1]`, for the inclusion
`j` of the punctured end trait: the commutation of `j_!` with the shift, `j_!` of `c⁻¹`, and the
counit of `j_! ⊣ j^*`. -/
def extensionShiftMap (e : FourierEnd)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab.{u + 1})
      (condensedRingObj Λ (puncturedEnd k e))))
    (c : L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B ≅ C⟦(1 : ℤ)⟧) :
    (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C) ⟦(1 : ℤ)⟧ ⟶ B :=
  (D((puncturedEndToTrait k e)_!open⟦Λ⟧).commShiftIso (1 : ℤ)).inv.app C ≫
    D((puncturedEndToTrait k e)_!open⟦Λ⟧).map c.inv ≫
    (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ
      (puncturedEndToTrait k e)).counit.app B

/-- The restriction `j^*` of `extensionShiftMap` is invertible: the counit of `j_! ⊣ j^*` becomes
invertible after `j^*`, since the unit is invertible for the open immersion `j`. -/
instance isIso_extensionShiftMap (e : FourierEnd)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab.{u + 1})
      (condensedRingObj Λ (puncturedEnd k e))))
    (c : L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B ≅ C⟦(1 : ℤ)⟧) :
    IsIso (L((puncturedEndToTrait k e)^*⟦Λ⟧).map (extensionShiftMap k Λ e B C c)) := by
  have : IsIso (L((puncturedEndToTrait k e)^*⟦Λ⟧).map
      ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ
        (puncturedEndToTrait k e)).counit.app B)) := by
    have : IsIso ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ
          (puncturedEndToTrait k e)).unit.app (L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B) ≫
        L((puncturedEndToTrait k e)^*⟦Λ⟧).map
          ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ
            (puncturedEndToTrait k e)).counit.app B)) := by
      rw [Adjunction.right_triangle_components]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_left
      ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ
        (puncturedEndToTrait k e)).unit.app (L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B)) _
  rw [extensionShiftMap, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The isomorphism of point stalk cohomology induced by `c : j^* B ≅ C[1]`: the stalk
cohomology in degree `-1` of the nearby cycles of `B` is that of `(j_! C)[1]` (the nearby cycles
invert `extensionShiftMap`), which is the stalk cohomology in degree `0` of the nearby cycles of
`j_! C`. -/
def extensionNearbyStalkIso (e : FourierEnd)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab.{u + 1})
      (condensedRingObj Λ (puncturedEnd k e))))
    (c : L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B ≅ C⟦(1 : ℤ)⟧)
    {F : Type u} [CommRing F]
    (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))) :
    pointStalkCohomology Λ (𝟙 (Spec (.of (endRing k))))
        (chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) B) x (-1) ≅
      pointStalkCohomology Λ (𝟙 (Spec (.of (endRing k))))
        (chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
          (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C)) x 0 :=
  (pointStalkCohomologyMapIso Λ (𝟙 (Spec (.of (endRing k))))
      (@asIso _ _ _ _ (((traitNearbyModel (endStrictRingHom k)
        (𝟙 (Spec (.of (endRing k))))).nearbyCycles Λ).map
          (L((strictChartProjection (endStrictRingHom k)
            (𝟙 (Spec (.of (endRing k)))))^*⟦Λ⟧).map (extensionShiftMap k Λ e B C c)))
        (isIso_identityChartNearbyCycles_map k Λ e (extensionShiftMap k Λ e B C c))) x (-1)).symm ≪≫
    pointStalkCohomologyMapIso Λ (𝟙 (Spec (.of (endRing k))))
      (chartNearbyCyclesShiftIso Λ (ι := endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
        (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C) 1) x (-1) ≪≫
    pointStalkCohomologyShiftIso Λ (𝟙 (Spec (.of (endRing k))))
      (chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
        (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C)) x 1 (-1) 0 (by norm_num)

/-- **Equivariance of `extensionNearbyStalkIso`**: it intertwines the stalk actions of the
nearby cycles of `B` in degree `-1` and of `j_! C` in degree `0`. -/
theorem extensionNearbyStalkIso_hom_comm (e : FourierEnd)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab.{u + 1})
      (condensedRingObj Λ (puncturedEnd k e))))
    (c : L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B ≅ C⟦(1 : ℤ)⟧)
    {F : Type u} [CommRing F]
    (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))))
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
    (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois (𝟙 (Spec (.of (endRing k)))) σ hσ =
      Spec.map (CommRingCat.ofHom τ) ≫ x) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (pointStalkAction Λ (𝟙 (Spec (.of (endRing k))))
          (chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) B)
          (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k)))) B) x σ hσ τ hx) ≫
        (extensionNearbyStalkIso k Λ e B C c x).hom =
      (extensionNearbyStalkIso k Λ e B C c x).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).map
          (pointStalkAction Λ (𝟙 (Spec (.of (endRing k))))
            (chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
              (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C))
            (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k))))
              (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C)) x σ hσ τ hx) :=
  iso_chain_hom_comm _ _ _ _ _ _ _
    (pointStalkCohomologyMapIso_hom_comm Λ x σ hσ τ hx
      (@asIso _ _ _ _ (((traitNearbyModel (endStrictRingHom k)
        (𝟙 (Spec (.of (endRing k))))).nearbyCycles Λ).map
          (L((strictChartProjection (endStrictRingHom k)
            (𝟙 (Spec (.of (endRing k)))))^*⟦Λ⟧).map (extensionShiftMap k Λ e B C c)))
        (isIso_identityChartNearbyCycles_map k Λ e (extensionShiftMap k Λ e B C c)))
      (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k))))
        ((D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C) ⟦(1 : ℤ)⟧))
      (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k)))) B)
      (nearbyCyclesAction_naturality Λ (f := 𝟙 (Spec (.of (endRing k))))
        (extensionShiftMap k Λ e B C c) σ hσ) (-1))
    (pointStalkCohomologyMapIso_hom_comm Λ x σ hσ τ hx
      (chartNearbyCyclesShiftIso Λ (ι := endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
        (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C) 1)
      (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k))))
        ((D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C) ⟦(1 : ℤ)⟧))
      (shiftedActionMaps Λ (chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
          (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C))
        (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k))))
          (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C)) 1)
      (nearbyCyclesAction_shift Λ (𝟙 (Spec (.of (endRing k))))
        (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C) 1 σ hσ) (-1))
    (pointStalkCohomologyShiftIso_hom_comm_shiftedActionMaps Λ x σ hσ τ hx
      (chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
        (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C))
      (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k))))
        (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C)) 1 (-1) 0 (by norm_num))

/-- **The generic stalk from the nearby cycles of an extension.** Let `B` be a complex on the
end trait and `c : j^* B ≅ C[1]` an isomorphism with the shift of a complex `C` on the punctured end
trait. Then the stalk cohomology in degree `-1` of the nearby cycles of `B` (on the identity chart,
at the lift of the closed point), with its arithmetic Galois action, is isomorphic to the generic
stalk of `C`, the stalk cohomology in degree `0` of the nearby cycles of `j_! C`. -/
theorem nearbyStalk_isEquivariantlyIsomorphic_genericStalk (e : FourierEnd)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab.{u + 1})
      (condensedRingObj Λ (puncturedEnd k e))))
    (c : L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B ≅ C⟦(1 : ℤ)⟧) :
    IsEquivariantlyIsomorphic
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
          (rationalPointStalkAction Λ
            (chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) B)
            (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k)))) B) (endClosedPoint k)
            (Category.comp_id _) σ))
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).map
          (rationalNearbyStalkAction Λ (f := 𝟙 (Spec (.of (endRing k))))
            (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C) (endClosedPoint k)
            (Category.comp_id _) σ)) :=
  ⟨extensionNearbyStalkIso k Λ e B C c (F := strictResidueRing k)
      (rationalStrictChartPoint (f := 𝟙 (Spec (.of (endRing k)))) (endClosedPoint k)
        (Category.comp_id _)), fun σ =>
    (extensionNearbyStalkIso_hom_comm k Λ e B C c _ σ
      (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
      (rationalStrictChartPoint_galois _ _ σ)).trans
    (congrArg ((extensionNearbyStalkIso k Λ e B C c (F := strictResidueRing k)
      (rationalStrictChartPoint (f := 𝟙 (Spec (.of (endRing k)))) (endClosedPoint k)
        (Category.comp_id _))).hom ≫ ·)
      (congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).map
        (rationalNearbyStalkAction_eq_rationalPointStalkAction Λ (f := 𝟙 (Spec (.of (endRing k))))
          (D((puncturedEndToTrait k e)_!open⟦Λ⟧).obj C) (endClosedPoint k)
          (Category.comp_id _) σ).symm))⟩

/-- `nearbyStalk_isEquivariantlyIsomorphic_genericStalk` for `ℓ`-adic coefficients, with the
action `endGenericStalkAction` on the generic stalk. -/
theorem nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction (ℓ : ℕ) [Fact ℓ.Prime]
    (e : FourierEnd)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of (endRing k))))))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (puncturedEnd k e))))
    (c : L((puncturedEndToTrait k e)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj B ≅ C⟦(1 : ℤ)⟧) :
    IsEquivariantlyIsomorphic
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor
          (ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj ℓ))) (-1)).map
          (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
            (chartNearbyCycles (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k)
              (𝟙 (Spec (.of (endRing k)))) B)
            (nearbyCyclesAction (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k)))) B)
            (endClosedPoint k) (Category.comp_id _) σ))
      (endGenericStalkAction k ℓ e C) :=
  nearbyStalk_isEquivariantlyIsomorphic_genericStalk k (Profinite.padicAlgClRingObj ℓ) e B C c

end IdentityChart

end Langlands.Henniart.Laumon
