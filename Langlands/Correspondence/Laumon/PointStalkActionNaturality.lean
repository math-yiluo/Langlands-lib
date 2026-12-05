import Langlands.Correspondence.Laumon.PointStalkGalois
import Langlands.Correspondence.Laumon.LocalFourierComparison

/-!
# Naturality and shift compatibility of the stalk actions

Let `C` be a complex on the special fibre of a strict chart, with maps `act σ : L(s_σ)^* C ⟶ C`
for the Galois automorphisms `s_σ` of the special fibre. Let `x : Spec F ⟶` (special fibre) be a
point and `τ : F →+* F` a ring endomorphism with the semilinear point condition
`x ≫ s_σ = Spec.map τ ≫ x`. The arithmetic action of `σ` on the stalk complex
`pointStalkComplex Λ f C x` is `pointStalkAction`. For an inertia element `τ` is the identity and
`x` is fixed by `s_σ`; for a Frobenius element `τ` is the induced automorphism of the residue
field. This file proves two properties of the action.

- `pointStalkAction_comp_pointComplexMap_pullback`: the action is natural along the maps of stalk
  complexes induced by a map `L(g)^* C₂ ⟶ C₁` that intertwines the actions on `C₂` and `C₁`. Here
  `g` maps the special fibre of one strict chart to that of another, and the two points
  `x₁` and `x₂ = x₁ ≫ g` satisfy the point condition with the same `τ`. The Library lemma
  `pointStalkAction_comp_pointComplexMap` (module `LocalFourierLisseLift`) treats maps of complexes
  on one special fibre. The proof is the diagram chase of the private lemmas
  `transport_naturality_aux` and `stalkAction_naturality_aux` for abstract functors, specialized to
  the derived pullbacks and pushforwards.
- `pointStalkAction_shiftedChartAction`: the action on `C[n]` given by the shifted maps
  `shiftedChartAction` corresponds to the shift of the action on `C`, through
  `pointStalkShiftIso`. The abstract chase is `stalkAction_shift_family_aux`. It is quantified over
  all objects, so the Library lemmas are never instantiated at a shifted object outside it.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Naturality

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (g : strictChartSpecial ι f₁ ⟶ strictChartSpecial ι f₂)
  (C₁ : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f₁)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι f₁))))
  (C₂ : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f₂)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι f₂))))
  (act₁ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj C₁ ⟶ C₁)
  (act₂ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).obj C₂ ⟶ C₂)
  (M : L((g)^*⟦Λ⟧).obj C₂ ⟶ C₁)
  {F : Type u} [CommRing F] (x₁ : Spec (.of F) ⟶ strictChartSpecial ι f₁)
  (x₂ : Spec (.of F) ⟶ strictChartSpecial ι f₂) (hx : x₁ ≫ g = x₂)

/-- The diagram chase behind `pointStalkSemilinearTransport_naturality`, for abstract functors
and natural isomorphisms, so that the instance in derived categories is obtained by substitution
and no objects of derived categories need to be unified. -/
private theorem transport_naturality_aux {𝒞₁ 𝒞₂ 𝒟 : Type*} [Category 𝒞₁] [Category 𝒞₂] [Category 𝒟]
    {Lx₁ : 𝒞₁ ⥤ 𝒟} {Lx₂ : 𝒞₂ ⥤ 𝒟} {Lτ : 𝒟 ⥤ 𝒟} {Ls₁ : 𝒞₁ ⥤ 𝒞₁} {Ls₂ : 𝒞₂ ⥤ 𝒞₂}
    {Lg : 𝒞₂ ⥤ 𝒞₁}
    (θ₁ : Lx₁ ⋙ Lτ ≅ Ls₁ ⋙ Lx₁) (θ₂ : Lx₂ ⋙ Lτ ≅ Ls₂ ⋙ Lx₂) (ψ : Lg ⋙ Ls₁ ≅ Ls₂ ⋙ Lg)
    (θ₁f : Ls₁ ⋙ Lx₁ ≅ Lx₁ ⋙ Lτ) (θ₂f : Ls₂ ⋙ Lx₂ ≅ Lx₂ ⋙ Lτ) (ψf : Ls₂ ⋙ Lg ≅ Lg ⋙ Ls₁)
    (h₁ : θ₁f = θ₁.symm) (h₂ : θ₂f = θ₂.symm) (h₃ : ψf = ψ.symm)
    (cO : Lx₂ ≅ Lg ⋙ Lx₁) (C₁ : 𝒞₁) (C₂ : 𝒞₂) (act₁ : Ls₁.obj C₁ ⟶ C₁)
    (act₂ : Ls₂.obj C₂ ⟶ C₂) (M : Lg.obj C₂ ⟶ C₁)
    (hM : Ls₁.map M ≫ act₁ = ψ.hom.app C₂ ≫ Lg.map act₂ ≫ M)
    (hpaste : cO.hom.app (Ls₂.obj C₂) ≫ Lx₁.map (ψf.hom.app C₂) ≫ θ₁f.hom.app (Lg.obj C₂) =
      θ₂f.hom.app C₂ ≫ Lτ.map (cO.hom.app C₂))
    (t₁ : Lτ.obj (Lx₁.obj C₁) ⟶ Lx₁.obj C₁) (t₂ : Lτ.obj (Lx₂.obj C₂) ⟶ Lx₂.obj C₂)
    (ht₁ : t₁ = θ₁.hom.app C₁ ≫ Lx₁.map act₁) (ht₂ : t₂ = θ₂.hom.app C₂ ≫ Lx₂.map act₂) :
    Lτ.map (cO.hom.app C₂ ≫ Lx₁.map M) ≫ t₁ = t₂ ≫ cO.hom.app C₂ ≫ Lx₁.map M := by
  subst h₁ h₂ h₃ ht₁ ht₂
  have paste' : θ₂.hom.app C₂ ≫ cO.hom.app (Ls₂.obj C₂) =
      Lτ.map (cO.hom.app C₂) ≫ θ₁.hom.app (Lg.obj C₂) ≫ Lx₁.map (ψ.hom.app C₂) := by
    dsimp only [Iso.symm_hom] at hpaste
    rw [← cancel_mono (Lx₁.map (ψ.inv.app C₂)), ← cancel_mono (θ₁.inv.app (Lg.obj C₂))]
    simp only [Category.assoc]
    have hψ : Lx₁.map (ψ.hom.app C₂) ≫ Lx₁.map (ψ.inv.app C₂) = 𝟙 _ :=
      (Lx₁.mapIso (ψ.app C₂)).hom_inv_id
    rw [hpaste, Iso.hom_inv_id_app_assoc, reassoc_of% hψ, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have hn₁ := θ₁.hom.naturality M
  have hn₂ := cO.hom.naturality act₂
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn₁ hn₂ paste' ⊢
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn₁, ← Functor.map_comp, hM, reassoc_of% hn₂, reassoc_of% paste']
  simp only [Functor.map_comp]

set_option maxHeartbeats 400000 in
/-- The semilinear transports commute with the map of stalks induced by an equivariant map
`M : Lg^* C₂ ⟶ C₁`. -/
theorem pointStalkSemilinearTransport_naturality (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (sq : CommSq g (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialGalois f₂ σ hσ) g)
    (hM : L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map M ≫ act₁ σ hσ =
      (pullbackSquareComparison Λ sq).hom.app C₂ ≫ L((g)^*⟦Λ⟧).map (act₂ σ hσ) ≫ M)
    (τ : F →+* F)
    (hx₁ : x₁ ≫ strictChartSpecialGalois f₁ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₁)
    (hx₂ : x₂ ≫ strictChartSpecialGalois f₂ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₂) :
    L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
        ((leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫ L((x₁)^*⟦Λ⟧).map M) ≫
        pointStalkSemilinearTransport Λ C₁ act₁ x₁ σ hσ τ hx₁ =
      pointStalkSemilinearTransport Λ C₂ act₂ x₂ σ hσ τ hx₂ ≫
        (leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫ L((x₁)^*⟦Λ⟧).map M :=
  transport_naturality_aux (pullbackSquareComparison Λ (CommSq.mk hx₁))
    (pullbackSquareComparison Λ (CommSq.mk hx₂)) (pullbackSquareComparison Λ sq)
    (pullbackSquareComparison Λ (CommSq.mk hx₁).flip)
    (pullbackSquareComparison Λ (CommSq.mk hx₂).flip) (pullbackSquareComparison Λ sq.flip)
    (pullbackSquareComparison_flip Λ _) (pullbackSquareComparison_flip Λ _)
    (pullbackSquareComparison_flip Λ _) (leftDerivedUpperStarCompOfEq Λ hx) C₁ C₂
    (act₁ σ hσ) (act₂ σ hσ) M hM
    (pullbackSquareComparison_hom_app_paste_of_eq Λ (CommSq.mk hx₁).flip sq.flip
      hx hx (CommSq.mk hx₂).flip C₂)
    _ _ (pointStalkSemilinearTransport_eq Λ C₁ act₁ x₁ σ hσ τ hx₁)
    (pointStalkSemilinearTransport_eq Λ C₂ act₂ x₂ σ hσ τ hx₂)

/-- The stalk actions `R(adj.homEquiv (cT ≫ LT(ε) ≫ t))` of semilinear transports `t` commute
with `R(G m)` for a map `m` that commutes with the transports. -/
private theorem stalkAction_naturality_aux {ℰ 𝒟 𝒢 : Type*} [Category ℰ] [Category 𝒟] [Category 𝒢]
    {Lz : ℰ ⥤ 𝒟} {Rz : 𝒟 ⥤ ℰ} (adj : Lz ⊣ Rz) (RΓ : ℰ ⥤ 𝒢) {Lτ : 𝒟 ⥤ 𝒟}
    (cT : Lz ≅ Lz ⋙ Lτ) {X₁ X₂ : 𝒟} (m : X₂ ⟶ X₁) (t₁ : Lτ.obj X₁ ⟶ X₁)
    (t₂ : Lτ.obj X₂ ⟶ X₂) (ht : Lτ.map m ≫ t₁ = t₂ ≫ m)
    (a₁ : RΓ.obj (Rz.obj X₁) ⟶ RΓ.obj (Rz.obj X₁)) (a₂ : RΓ.obj (Rz.obj X₂) ⟶ RΓ.obj (Rz.obj X₂))
    (ha₁ : a₁ = RΓ.map (adj.homEquiv _ _
      (cT.hom.app (Rz.obj X₁) ≫ Lτ.map (adj.counit.app X₁) ≫ t₁)))
    (ha₂ : a₂ = RΓ.map (adj.homEquiv _ _
      (cT.hom.app (Rz.obj X₂) ≫ Lτ.map (adj.counit.app X₂) ≫ t₂)))
    (b : RΓ.obj (Rz.obj X₂) ⟶ RΓ.obj (Rz.obj X₁)) (hb : b = RΓ.map (Rz.map m)) :
    a₂ ≫ b = b ≫ a₁ := by
  subst ha₁ ha₂ hb
  rw [← RΓ.map_comp, ← RΓ.map_comp, ← adj.homEquiv_naturality_right,
    ← adj.homEquiv_naturality_left]
  refine congrArg (fun f => RΓ.map (adj.homEquiv _ _ f)) ?_
  have hn := cT.hom.naturality (Rz.map m)
  dsimp only [Functor.comp_map] at hn
  simp only [Category.assoc]
  have hc : Lz.map (Rz.map m) ≫ adj.counit.app X₁ = adj.counit.app X₂ ≫ m :=
    adj.counit_naturality m
  rw [reassoc_of% hn, ← Functor.map_comp_assoc, hc, Functor.map_comp_assoc, ht]

/-- **Naturality of the stalk action.** Let `g` map the special fibre of a strict chart `f₁` to
that of `f₂`, commuting with the automorphisms of `σ` (`sq`), and let `M : Lg^* C₂ ⟶ C₁` intertwine
the pulled-back maps `act₂ σ` with `act₁ σ` through the pullback comparison of `sq`. Let the
points `x₁` and `x₂ = x₁ ≫ g` satisfy the semilinear point conditions `x₁ ≫ s_σ = Spec.map τ ≫ x₁`
and `x₂ ≫ s_σ = Spec.map τ ≫ x₂` with the same ring endomorphism `τ` (the identity for inertia,
the residue automorphism for Frobenius). Then the map of stalk coefficient complexes induced by
`M` intertwines the stalk actions of `σ`. -/
theorem pointStalkAction_comp_pointComplexMap_pullback (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (sq : CommSq g (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialGalois f₂ σ hσ) g)
    (hM : L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map M ≫ act₁ σ hσ =
      (pullbackSquareComparison Λ sq).hom.app C₂ ≫ L((g)^*⟦Λ⟧).map (act₂ σ hσ) ≫ M)
    (τ : F →+* F)
    (hx₁ : x₁ ≫ strictChartSpecialGalois f₁ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₁)
    (hx₂ : x₂ ≫ strictChartSpecialGalois f₂ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x₂) :
    pointStalkAction Λ f₂ C₂ act₂ x₂ σ hσ τ hx₂ ≫
        pointComplexMap Λ ((leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫
          L((x₁)^*⟦Λ⟧).map M) =
      pointComplexMap Λ ((leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫
          L((x₁)^*⟦Λ⟧).map M) ≫
        pointStalkAction Λ f₁ C₁ act₁ x₁ σ hσ τ hx₁ :=
  stalkAction_naturality_aux (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ))))
    ((leftDerivedUpperStarCompOfEq Λ hx).hom.app C₂ ≫ L((x₁)^*⟦Λ⟧).map M)
    (pointStalkSemilinearTransport Λ C₁ act₁ x₁ σ hσ τ hx₁)
    (pointStalkSemilinearTransport Λ C₂ act₂ x₂ σ hσ τ hx₂)
    (pointStalkSemilinearTransport_naturality Λ g C₁ C₂ act₁ act₂ M x₁ x₂ hx σ hσ sq hM τ hx₁ hx₂)
    _ _ (pointStalkAction_eq_transport Λ C₁ act₁ x₁ σ hσ τ hx₁)
    (pointStalkAction_eq_transport Λ C₂ act₂ x₂ σ hσ τ hx₂) _ rfl

end Naturality

section Shift

/-- The shift of a map `a : F X ⟶ X` for an endofunctor `F` compatible with the shifts: the map
`F (X[n]) ≅ (F X)[n] ⟶ X[n]` given by the shift compatibility of `F` and the shift of `a`. -/
def shiftedEndoMap {𝒞 : Type*} [Category 𝒞] [HasShift 𝒞 ℤ] {F : 𝒞 ⥤ 𝒞} [F.CommShift ℤ]
    {X : 𝒞} (a : F.obj X ⟶ X) (n : ℤ) : F.obj (X⟦n⟧) ⟶ X⟦n⟧ :=
  (F.commShiftIso n).hom.app X ≫ a⟦n⟧'

/-- The adjoint `adj.homEquiv A Y f` of `f : Lz A ⟶ Y` commutes with the shifts, for an
adjunction compatible with the shifts. -/
theorem homEquiv_shift_aux {ℰ 𝒟 : Type*} [Category ℰ] [Category 𝒟] [HasShift ℰ ℤ]
    [HasShift 𝒟 ℤ] {Lz : ℰ ⥤ 𝒟} {Rz : 𝒟 ⥤ ℰ} [Lz.CommShift ℤ] [Rz.CommShift ℤ]
    (adj : Lz ⊣ Rz) [adj.CommShift ℤ] {A : ℰ} {Y : 𝒟} (f : Lz.obj A ⟶ Y) (n : ℤ) :
    (adj.homEquiv A Y f) ⟦n⟧' =
      adj.homEquiv _ _ ((Lz.commShiftIso n).hom.app A ≫ f⟦n⟧') ≫
        (Rz.commShiftIso n).hom.app Y := by
  rw [adj.homEquiv_unit, adj.homEquiv_unit, Functor.map_comp, adj.shift_unit_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.commShiftIso_hom_naturality]

/-- The diagram chase behind `pointStalkAction_shiftedChartAction`, for abstract functors
compatible with the shifts: the shift isomorphism of stalk complexes intertwines the stalk
action on `C[n]`, formed from the shifted maps, with the shift of the stalk action on `C`. -/
theorem stalkAction_shift_aux {𝒞 𝒟 ℰ 𝒢 : Type*} {_ : Category 𝒞} {_ : Category 𝒟}
    {_ : Category ℰ} {_ : Category 𝒢} {_ : HasShift 𝒞 ℤ} {_ : HasShift 𝒟 ℤ} {_ : HasShift ℰ ℤ}
    {_ : HasShift 𝒢 ℤ}
    {Lx : 𝒞 ⥤ 𝒟} {Ls : 𝒞 ⥤ 𝒞} {Lτ : 𝒟 ⥤ 𝒟} {Lz : ℰ ⥤ 𝒟} {Rz : 𝒟 ⥤ ℰ} {RΓ : ℰ ⥤ 𝒢}
    {_ : Lx.CommShift ℤ} {_ : Ls.CommShift ℤ} {_ : Lτ.CommShift ℤ} {_ : Lz.CommShift ℤ}
    {_ : Rz.CommShift ℤ} {_ : RΓ.CommShift ℤ} (adj : Lz ⊣ Rz) [adj.CommShift ℤ]
    (θ : Lx ⋙ Lτ ≅ Ls ⋙ Lx) [NatTrans.CommShift θ.hom ℤ]
    (cT : Lz ≅ Lz ⋙ Lτ) [NatTrans.CommShift cT.hom ℤ]
    (C : 𝒞) (act : Ls.obj C ⟶ C) (n : ℤ)
    (t : Lτ.obj (Lx.obj C) ⟶ Lx.obj C) (ht : t = θ.hom.app C ≫ Lx.map act)
    (t' : Lτ.obj (Lx.obj (C⟦n⟧)) ⟶ Lx.obj (C⟦n⟧))
    (act' : Ls.obj (C⟦n⟧) ⟶ C⟦n⟧) (hact' : act' = shiftedEndoMap act n)
    (ht' : t' = θ.hom.app (C⟦n⟧) ≫ Lx.map act')
    (a : RΓ.obj (Rz.obj (Lx.obj C)) ⟶ RΓ.obj (Rz.obj (Lx.obj C)))
    (ha : a = RΓ.map (adj.homEquiv _ _
      (cT.hom.app (Rz.obj (Lx.obj C)) ≫ Lτ.map (adj.counit.app (Lx.obj C)) ≫ t)))
    (a' : RΓ.obj (Rz.obj (Lx.obj (C⟦n⟧))) ⟶ RΓ.obj (Rz.obj (Lx.obj (C⟦n⟧))))
    (ha' : a' = RΓ.map (adj.homEquiv _ _
      (cT.hom.app (Rz.obj (Lx.obj (C⟦n⟧))) ≫ Lτ.map (adj.counit.app (Lx.obj (C⟦n⟧))) ≫ t')))
    (p : RΓ.obj (Rz.obj (Lx.obj (C⟦n⟧))) ⟶ (RΓ.obj (Rz.obj (Lx.obj C))) ⟦n⟧)
    (hp : p = RΓ.map (Rz.map ((Lx.commShiftIso n).hom.app C) ≫
        (Rz.commShiftIso n).hom.app (Lx.obj C)) ≫
      (RΓ.commShiftIso n).hom.app (Rz.obj (Lx.obj C))) :
    a' ≫ p = p ≫ a⟦n⟧' := by
  subst ht ht' ha ha' hp hact'
  unfold shiftedEndoMap
  -- the shift of the transport
  have T1 : θ.hom.app (C⟦n⟧) ≫ Lx.map ((Ls.commShiftIso n).hom.app C ≫ act⟦n⟧') ≫
      (Lx.commShiftIso n).hom.app C =
      Lτ.map ((Lx.commShiftIso n).hom.app C) ≫ (Lτ.commShiftIso n).hom.app (Lx.obj C) ≫
        (θ.hom.app C ≫ Lx.map act) ⟦n⟧' := by
    have h₁ := NatTrans.shift_app_comm θ.hom n C
    have h₂ := Functor.commShiftIso_hom_naturality Lx act n
    simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h₁
    dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂ ⊢
    rw [Functor.map_comp, Category.assoc, h₂, ← reassoc_of% h₁, Functor.map_comp]
  -- the shift of the counit
  have T2 : adj.counit.app (Lx.obj (C⟦n⟧)) ≫ (Lx.commShiftIso n).hom.app C =
      Lz.map (Rz.map ((Lx.commShiftIso n).hom.app C) ≫ (Rz.commShiftIso n).hom.app (Lx.obj C)) ≫
        (Lz.commShiftIso n).hom.app (Rz.obj (Lx.obj C)) ≫
        (adj.counit.app (Lx.obj C)) ⟦n⟧' := by
    have h₁ : Lz.map (Rz.map ((Lx.commShiftIso n).hom.app C)) ≫
        adj.counit.app ((Lx.obj C) ⟦n⟧) =
        adj.counit.app (Lx.obj (C⟦n⟧)) ≫ (Lx.commShiftIso n).hom.app C :=
      adj.counit_naturality _
    have h₂ := adj.commShiftIso_hom_app_counit_app_shift ℤ n (Lx.obj C)
    simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h₂
    dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂ ⊢
    rw [← h₁, ← h₂, Functor.map_comp, Category.assoc]
  -- the shift of the comparison `cT`
  have T4 : cT.hom.app ((Rz.obj (Lx.obj C)) ⟦n⟧) ≫
      Lτ.map ((Lz.commShiftIso n).hom.app (Rz.obj (Lx.obj C))) ≫
        (Lτ.commShiftIso n).hom.app (Lz.obj (Rz.obj (Lx.obj C))) =
      (Lz.commShiftIso n).hom.app (Rz.obj (Lx.obj C)) ≫
        (cT.hom.app (Rz.obj (Lx.obj C))) ⟦n⟧' := by
    have h := NatTrans.shift_app_comm cT.hom n (Rz.obj (Lx.obj C))
    simp only [Functor.commShiftIso_comp_hom_app] at h
    dsimp only [Functor.comp_obj, Functor.comp_map] at h ⊢
    rw [h]
  have key2 : (cT.hom.app (Rz.obj (Lx.obj (C⟦n⟧))) ≫
      Lτ.map (adj.counit.app (Lx.obj (C⟦n⟧))) ≫ θ.hom.app (C⟦n⟧) ≫
        Lx.map ((Ls.commShiftIso n).hom.app C ≫ act⟦n⟧')) ≫ (Lx.commShiftIso n).hom.app C =
      Lz.map (Rz.map ((Lx.commShiftIso n).hom.app C) ≫ (Rz.commShiftIso n).hom.app (Lx.obj C)) ≫
        (Lz.commShiftIso n).hom.app (Rz.obj (Lx.obj C)) ≫
        (cT.hom.app (Rz.obj (Lx.obj C)) ≫ Lτ.map (adj.counit.app (Lx.obj C)) ≫
          θ.hom.app C ≫ Lx.map act) ⟦n⟧' := by
    have T3 := cT.hom.naturality
      (Rz.map ((Lx.commShiftIso n).hom.app C) ≫ (Rz.commShiftIso n).hom.app (Lx.obj C))
    have T5 := Functor.commShiftIso_hom_naturality Lτ (adj.counit.app (Lx.obj C)) n
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at T1 T2 T3 T4 T5 ⊢
    simp only [Category.assoc]
    rw [T1, ← Functor.map_comp_assoc, T2, Lτ.map_comp (Lz.map _), Category.assoc,
      ← reassoc_of% T3, Lτ.map_comp ((Lz.commShiftIso n).hom.app _), Category.assoc,
      reassoc_of% T5, reassoc_of% T4]
    simp only [Functor.map_comp, Category.assoc]
  have key : adj.homEquiv _ _ (cT.hom.app (Rz.obj (Lx.obj (C⟦n⟧))) ≫
      Lτ.map (adj.counit.app (Lx.obj (C⟦n⟧))) ≫ θ.hom.app (C⟦n⟧) ≫
        Lx.map ((Ls.commShiftIso n).hom.app C ≫ act⟦n⟧')) ≫
      (Rz.map ((Lx.commShiftIso n).hom.app C) ≫ (Rz.commShiftIso n).hom.app (Lx.obj C)) =
      (Rz.map ((Lx.commShiftIso n).hom.app C) ≫ (Rz.commShiftIso n).hom.app (Lx.obj C)) ≫
        (adj.homEquiv _ _ (cT.hom.app (Rz.obj (Lx.obj C)) ≫
          Lτ.map (adj.counit.app (Lx.obj C)) ≫ θ.hom.app C ≫ Lx.map act)) ⟦n⟧' := by
    rw [homEquiv_shift_aux, ← Category.assoc, ← adj.homEquiv_naturality_right, key2,
      adj.homEquiv_naturality_left, Category.assoc]
    rfl
  simp only [Category.assoc]
  rw [← Functor.commShiftIso_hom_naturality, ← RΓ.map_comp_assoc, ← RΓ.map_comp_assoc, key]

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

/-- `stalkAction_shift_aux` for families: the transports `T` and the stalk actions `Act` are given
as functions of an object and of a family `a` of maps, through hypotheses valid for every object.
The hypotheses are then used only at `C` and `C[n]` inside the abstract proof, so that the instance
in derived categories needs the transport formula only for a variable object. -/
theorem stalkAction_shift_family_aux {𝒞 𝒟 ℰ 𝒢 : Type*} {_ : Category 𝒞} {_ : Category 𝒟}
    {_ : Category ℰ} {_ : Category 𝒢} {_ : HasShift 𝒞 ℤ} {_ : HasShift 𝒟 ℤ} {_ : HasShift ℰ ℤ}
    {_ : HasShift 𝒢 ℤ}
    {Lx : 𝒞 ⥤ 𝒟} {Ls : 𝒞 ⥤ 𝒞} {Lτ : 𝒟 ⥤ 𝒟} {Lz : ℰ ⥤ 𝒟} {Rz : 𝒟 ⥤ ℰ} {RΓ : ℰ ⥤ 𝒢}
    {_ : Lx.CommShift ℤ} {_ : Ls.CommShift ℤ} {_ : Lτ.CommShift ℤ} {_ : Lz.CommShift ℤ}
    {_ : Rz.CommShift ℤ} {_ : RΓ.CommShift ℤ} (adj : Lz ⊣ Rz) [adj.CommShift ℤ]
    (θ : Lx ⋙ Lτ ≅ Ls ⋙ Lx) [NatTrans.CommShift θ.hom ℤ]
    (cT : Lz ≅ Lz ⋙ Lτ) [NatTrans.CommShift cT.hom ℤ]
    {Fam : 𝒞 → Sort*} (ev : ∀ C', Fam C' → (Ls.obj C' ⟶ C'))
    (T : ∀ C', Fam C' → (Lτ.obj (Lx.obj C') ⟶ Lx.obj C'))
    (hT : ∀ C' a, T C' a = θ.hom.app C' ≫ Lx.map (ev C' a))
    (Act : ∀ C', Fam C' → (RΓ.obj (Rz.obj (Lx.obj C')) ⟶ RΓ.obj (Rz.obj (Lx.obj C'))))
    (hAct : ∀ C' a, Act C' a = RΓ.map (adj.homEquiv _ _
      (cT.hom.app (Rz.obj (Lx.obj C')) ≫ Lτ.map (adj.counit.app (Lx.obj C')) ≫ T C' a)))
    (C : 𝒞) (a : Fam C) (n : ℤ) (a' : Fam (C⟦n⟧))
    (hact' : ev (C⟦n⟧) a' = shiftedEndoMap (ev C a) n)
    (p : RΓ.obj (Rz.obj (Lx.obj (C⟦n⟧))) ⟶ (RΓ.obj (Rz.obj (Lx.obj C))) ⟦n⟧)
    (hp : p = RΓ.map (Rz.map ((Lx.commShiftIso n).hom.app C) ≫
        (Rz.commShiftIso n).hom.app (Lx.obj C)) ≫
      (RΓ.commShiftIso n).hom.app (Rz.obj (Lx.obj C))) :
    Act (C⟦n⟧) a' ≫ p = p ≫ (Act C a) ⟦n⟧' :=
  stalkAction_shift_aux adj θ cT C (ev C a) n (T C a) (hT C a) (T (C⟦n⟧) a') (ev (C⟦n⟧) a')
    hact' (hT (C⟦n⟧) a') (Act C a) (hAct C a) (Act (C⟦n⟧) a') (hAct (C⟦n⟧) a') p hp

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

/-- The maps `L(s_σ)^*(C[n]) ⟶ C[n]` induced on `C[n]` by maps `act σ : L(s_σ)^* C ⟶ C`, through
the shift compatibility of `L(s_σ)^*` (`shiftedEndoMap`). -/
def shiftedChartAction
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C) (n : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (C⟦n⟧) ⟶ C⟦n⟧ :=
  shiftedEndoMap (act σ hσ) n

/-- **The stalk action commutes with the shifts.** For maps `act σ : L(s_σ)^* C ⟶ C`, let `C[n]`
carry the maps `shiftedChartAction act n`. Then
`pointStalkShiftIso` intertwines the stalk action on `C[n]` with the shift of the stalk action on
`C`. -/
theorem pointStalkAction_shiftedChartAction
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    pointStalkAction Λ f (C⟦n⟧) (shiftedChartAction Λ act n) x σ hσ τ hx ≫
        (pointStalkShiftIso Λ f C x n).hom =
      (pointStalkShiftIso Λ f C x n).hom ≫ (pointStalkAction Λ f C act x σ hσ τ hx) ⟦n⟧'  :=
  stalkAction_shift_family_aux
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    (pullbackSquareComparison Λ (CommSq.mk hx))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ))))
    (Fam := fun C' => ∀ (σ' : Gal(endGenericClosure k/endField k))
      (hσ' : (strictRingGalois σ').comp ι = ι),
      L((strictChartSpecialGalois f σ' hσ')^*⟦Λ⟧).obj C' ⟶ C')
    (fun _ a => a σ hσ) (fun C' a => pointStalkSemilinearTransport Λ C' a x σ hσ τ hx)
    (fun C' a => pointStalkSemilinearTransport_eq Λ C' a x σ hσ τ hx)
    (fun C' a => pointStalkAction Λ f C' a x σ hσ τ hx)
    (fun C' a => pointStalkAction_eq_transport Λ C' a x σ hσ τ hx)
    C act n (shiftedChartAction Λ act n) rfl _ rfl

end Shift

end Langlands.Henniart.Laumon
