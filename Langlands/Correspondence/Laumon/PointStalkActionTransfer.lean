import Langlands.Correspondence.Laumon.PointStalkPullbackShift
import Langlands.Correspondence.Laumon.PointStalkGalois
import Langlands.Correspondence.Laumon.VanishingStalkFromNearby
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocalizingBaseChange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.SquareComparisonCoherence

/-!
# Equivariance of point stalk cohomology along shifts and pullbacks

The isomorphisms of `PointStalkPullbackShift` intertwine the stalk actions:

* for maps `act σ : L(s_σ)^* C ⟶ C`, the shifted maps on `C[a]` induce on the stalk cohomology of
  `C[a]` in degree `n` the action that `act` induces on the stalk cohomology of `C` in degree
  `a + n`;
* for a map `m` of strict special fibres commuting with the Galois automorphisms, the maps on
  `Lm^* C` obtained from `act` through the pullback comparison induce at a point `y` the action
  that `act` induces at `y ≫ m`.

The shift statement rests on an abstract computation. Let `G ⊣ R` be an adjunction, `E` an
endofunctor and `c : G ⟶ G ⋙ E` a natural transformation, all compatible with the shifts. For a
semilinear map `E P ⟶ P`, the endomorphism of `R P` adjoint to the composite
`G (R P) ⟶ E (G (R P)) ⟶ E P ⟶ P`, formed from `c`, the counit and the semilinear map, is
intertwined by the shift comparison of `R` with the shift of the endomorphism for the shifted
semilinear map.

The semilinear transports are compared through the abstract lemmas `transport_family_shift` and
`transport_family_pullback`, which take the equations `pointStalkSemilinearTransport_eq` for all
complexes at once. The family equations apply the comparison isomorphisms to a variable complex.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section AbstractNaturality

variable {𝒵 𝒜 : Type*} [Category 𝒵] [Category 𝒜] {G : 𝒵 ⥤ 𝒜} {R : 𝒜 ⥤ 𝒵} (adj : G ⊣ R)
  (E : 𝒜 ⥤ 𝒜) (c : G ⟶ G ⋙ E)

/-- For an adjunction `G ⊣ R`, an endofunctor `E` and a map `c : G ⟶ G ⋙ E`, the endomorphisms
of `R P` and `R P'` adjoint to `G R P ⟶ E G R P ⟶ E P ⟶ P` for maps `a : E P ⟶ P` and
`a' : E P' ⟶ P'` are intertwined by `R e` whenever `e : P ⟶ P'` intertwines `a` and `a'`. -/
theorem adjointSemilinearEndo_naturality {P P' : 𝒜} (e : P ⟶ P') (a : E.obj P ⟶ P)
    (a' : E.obj P' ⟶ P') (w : a ≫ e = E.map e ≫ a') :
    adj.homEquiv _ _ (c.app (R.obj P) ≫ E.map (adj.counit.app P) ≫ a) ≫ R.map e =
      R.map e ≫ adj.homEquiv _ _ (c.app (R.obj P') ≫ E.map (adj.counit.app P') ≫ a') := by
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
  congr 1
  have hε := adj.counit.naturality e
  simp only [Functor.comp_map, Functor.id_map] at hε
  have hc := c.naturality (R.map e)
  simp only [Functor.comp_map] at hc
  rw [Category.assoc, Category.assoc, w, ← E.map_comp_assoc, ← hε, E.map_comp_assoc,
    ← reassoc_of% hc]

end AbstractNaturality

section AbstractShift

variable {𝒵 𝒜 : Type*} [Category 𝒵] [Category 𝒜] [HasShift 𝒵 ℤ] [HasShift 𝒜 ℤ]
  {G : 𝒵 ⥤ 𝒜} {R : 𝒜 ⥤ 𝒵} (adj : G ⊣ R) [G.CommShift ℤ] [R.CommShift ℤ] [adj.CommShift ℤ]
  (E : 𝒜 ⥤ 𝒜) [E.CommShift ℤ] (c : G ⟶ G ⋙ E) [NatTrans.CommShift c ℤ]

/-- For an adjunction `G ⊣ R` and an endofunctor `E` compatible with the shifts, and a map
`c : G ⟶ G ⋙ E` compatible with the shifts, the endomorphism of `R P` adjoint to
`G R P ⟶ E G R P ⟶ E P ⟶ P` for a map `a : E P ⟶ P` commutes with the shifts: the shifted map
`E(P[n]) ≅ (E P)[n] ⟶ P[n]` gives the shifted endomorphism. -/
theorem adjointSemilinearEndo_shift (P : 𝒜) (a : E.obj P ⟶ P) (n : ℤ) :
    adj.homEquiv _ _ (c.app (R.obj (P⟦n⟧)) ≫ E.map (adj.counit.app (P⟦n⟧)) ≫
        (E.commShiftIso n).hom.app P ≫ a⟦n⟧') ≫ (R.commShiftIso n).hom.app P =
      (R.commShiftIso n).hom.app P ≫
        (adj.homEquiv _ _ (c.app (R.obj P) ≫ E.map (adj.counit.app P) ≫ a)) ⟦n⟧' := by
  have hc := NatTrans.shift_app_comm c n (R.obj P)
  have hε := Adjunction.commShiftIso_hom_app_counit_app_shift adj ℤ n P
  rw [Functor.commShiftIso_comp_hom_app] at hc hε
  have key : c.app (R.obj (P⟦n⟧)) ≫ E.map (adj.counit.app (P⟦n⟧)) ≫
        (E.commShiftIso n).hom.app P ≫ a⟦n⟧' =
      G.map ((R.commShiftIso n).hom.app P) ≫ (G.commShiftIso n).hom.app (R.obj P) ≫
        (c.app (R.obj P) ≫ E.map (adj.counit.app P) ≫ a) ⟦n⟧' := by
    rw [← hε]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% hc]
    have hE := (E.commShiftIso n).hom.naturality (adj.counit.app P)
    simp only [Functor.comp_map] at hE
    have hN := c.naturality ((R.commShiftIso n).hom.app P)
    simp only [Functor.comp_map] at hN
    rw [← reassoc_of% hE, reassoc_of% hN]
  rw [key]
  generalize c.app (R.obj P) ≫ E.map (adj.counit.app P) ≫ a = g
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, (shiftFunctor 𝒵 n).map_comp,
    Adjunction.shift_unit_app]
  have hR := (R.commShiftIso n).hom.naturality g
  simp only [Functor.comp_map] at hR
  have hU := adj.unit.naturality ((R.commShiftIso n).hom.app P)
  simp only [Functor.id_map, Functor.comp_map] at hU
  simp only [Functor.map_comp, Category.assoc]
  rw [← hR, reassoc_of% hU]

/-- The shift compatibility of the adjoint endomorphisms after a further functor `Γ` compatible
with the shifts, for a map `a' : E P' ⟶ P'` which corresponds under `g : P' ⟶ P[n]` to the
shifted map `E(P[n]) ≅ (E P)[n] ⟶ P[n]` of `a : E P ⟶ P`. -/
theorem adjointSemilinearEndo_shift_of_comp {𝒲 : Type*} [Category 𝒲] [HasShift 𝒲 ℤ]
    (Γ : 𝒵 ⥤ 𝒲) [Γ.CommShift ℤ] {P' P : 𝒜} (n : ℤ) (g : P' ⟶ P⟦n⟧) (a : E.obj P ⟶ P)
    (a' : E.obj P' ⟶ P')
    (h : a' ≫ g = E.map g ≫ (E.commShiftIso n).hom.app P ≫ a⟦n⟧') :
    Γ.map (adj.homEquiv _ _ (c.app (R.obj P') ≫ E.map (adj.counit.app P') ≫ a')) ≫
        Γ.map (R.map g ≫ (R.commShiftIso n).hom.app P) ≫ (Γ.commShiftIso n).hom.app (R.obj P) =
      (Γ.map (R.map g ≫ (R.commShiftIso n).hom.app P) ≫ (Γ.commShiftIso n).hom.app (R.obj P)) ≫
        (Γ.map (adj.homEquiv _ _ (c.app (R.obj P) ≫ E.map (adj.counit.app P) ≫ a))) ⟦n⟧' := by
  have h₁ := adjointSemilinearEndo_naturality adj E c g a'
    ((E.commShiftIso n).hom.app P ≫ a⟦n⟧') h
  have h₂ := adjointSemilinearEndo_shift adj E c P a n
  have h₃ := (Γ.commShiftIso n).hom.naturality
    (adj.homEquiv _ _ (c.app (R.obj P) ≫ E.map (adj.counit.app P) ≫ a))
  simp only [Functor.comp_map] at h₃
  rw [← Γ.map_comp_assoc, reassoc_of% h₁, h₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [h₃]

/-- A map `φ : P ⋙ T ⟶ Q ⋙ P` compatible with the shifts carries the shifted map
`Q(C[n]) ≅ (Q C)[n] ⟶ C[n]` of `a : Q C ⟶ C` to the shift of `φ_C ≫ P a`. -/
theorem natTrans_comp_map_shift {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [HasShift 𝒞 ℤ]
    [HasShift 𝒟 ℤ] (P : 𝒞 ⥤ 𝒟) (T : 𝒟 ⥤ 𝒟) (Q : 𝒞 ⥤ 𝒞) [P.CommShift ℤ] [T.CommShift ℤ]
    [Q.CommShift ℤ] (φ : P ⋙ T ⟶ Q ⋙ P) [NatTrans.CommShift φ ℤ] (C : 𝒞) (a : Q.obj C ⟶ C)
    (n : ℤ) {a' : Q.obj (C⟦n⟧) ⟶ C⟦n⟧} (ha' : a' = (Q.commShiftIso n).hom.app C ≫ a⟦n⟧')
    {t : T.obj (P.obj C) ⟶ P.obj C} (ht : t = φ.app C ≫ P.map a)
    {t' : T.obj (P.obj (C⟦n⟧)) ⟶ P.obj (C⟦n⟧)} (ht' : t' = φ.app (C⟦n⟧) ≫ P.map a') :
    t' ≫ (P.commShiftIso n).hom.app C =
      T.map ((P.commShiftIso n).hom.app C) ≫ (T.commShiftIso n).hom.app (P.obj C) ≫ t⟦n⟧' := by
  subst ha' ht ht'
  have hP := NatTrans.shift_app_comm φ n C
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at hP
  have hN := (P.commShiftIso n).hom.naturality a
  simp only [Functor.comp_map] at hN
  simp only [Functor.map_comp, Category.assoc]
  rw [hN, ← reassoc_of% hP]

/-- Shift compatibility of a family of transports `t D a = φ_D ≫ P (ev D a)`, indexed by the
objects `D` and the data `a : Act D`: if `ev (C[n]) act'` is the shifted map
`Q(C[n]) ≅ (Q C)[n] ⟶ C[n]` of `ev C act`, then `t (C[n]) act'` is the shift of `t C act`. The
defining equations `ht` are supplied for all objects at once. -/
theorem transport_family_shift {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [HasShift 𝒞 ℤ]
    [HasShift 𝒟 ℤ] (P : 𝒞 ⥤ 𝒟) (T : 𝒟 ⥤ 𝒟) (Q : 𝒞 ⥤ 𝒞) [P.CommShift ℤ] [T.CommShift ℤ]
    [Q.CommShift ℤ] (φ : P ⋙ T ⟶ Q ⋙ P) [NatTrans.CommShift φ ℤ] {Act : 𝒞 → Sort*}
    (ev : ∀ D, Act D → (Q.obj D ⟶ D)) (t : ∀ D, Act D → (T.obj (P.obj D) ⟶ P.obj D))
    (ht : ∀ D (a : Act D), t D a = φ.app D ≫ P.map (ev D a)) (C : 𝒞) (act : Act C) (n : ℤ)
    (act' : Act (C⟦n⟧)) (hact : ev _ act' = (Q.commShiftIso n).hom.app C ≫ (ev C act) ⟦n⟧') :
    t (C⟦n⟧) act' ≫ (P.commShiftIso n).hom.app C =
      T.map ((P.commShiftIso n).hom.app C) ≫ (T.commShiftIso n).hom.app (P.obj C) ≫
        (t C act) ⟦n⟧' :=
  natTrans_comp_map_shift P T Q φ C (ev C act) n hact (ht C act) (ht _ act')

end AbstractShift

/-- Endomorphisms intertwined by two composable isomorphisms are intertwined by their
composite. -/
private theorem comp_trans_hom_comm {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞} {a : X ⟶ X}
    {b : Y ⟶ Y} {c : Z ⟶ Z} (e₁ : X ≅ Y) (e₂ : Y ≅ Z) (h₁ : a ≫ e₁.hom = e₁.hom ≫ b)
    (h₂ : b ≫ e₂.hom = e₂.hom ≫ c) : a ≫ (e₁ ≪≫ e₂).hom = (e₁ ≪≫ e₂).hom ≫ c := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% h₁, h₂]

/-- Pullback compatibility of families of transports. Let `e : Py ≅ M ⋙ Px`, and let `ψ`, `φx`,
`φy` be isomorphisms whose inverses `ψ'`, `φx'`, `φy'` satisfy the vertical pasting law `hvert`.
For transports `t₁ D a = φx_D ≫ Px (ev₁ D a)` and `t₂ D a = φy_D ≫ Py (ev₂ D a)`, and data with
`ev₁ (M C) act₁ = ψ_C ≫ M (ev₂ C act)`, the map `e⁻¹_C` intertwines `t₁ (M C) act₁` with
`t₂ C act`. -/
theorem transport_family_pullback {𝒞₁ 𝒞₂ 𝒟 : Type*} [Category 𝒞₁] [Category 𝒞₂] [Category 𝒟]
    {M : 𝒞₂ ⥤ 𝒞₁} {Px : 𝒞₁ ⥤ 𝒟} {Py : 𝒞₂ ⥤ 𝒟} {T : 𝒟 ⥤ 𝒟} {Q₁ : 𝒞₁ ⥤ 𝒞₁}
    {Q₂ : 𝒞₂ ⥤ 𝒞₂} {e : Py ≅ M ⋙ Px} {ψ' : Q₂ ⋙ M ≅ M ⋙ Q₁} {φx' : Q₁ ⋙ Px ≅ Px ⋙ T}
    {φy' : Q₂ ⋙ Py ≅ Py ⋙ T}
    (hvert : ∀ K, e.hom.app (Q₂.obj K) ≫ Px.map (ψ'.hom.app K) ≫ φx'.hom.app (M.obj K) =
      φy'.hom.app K ≫ T.map (e.hom.app K))
    {ψ : M ⋙ Q₁ ≅ Q₂ ⋙ M} {φx : Px ⋙ T ≅ Q₁ ⋙ Px} {φy : Py ⋙ T ≅ Q₂ ⋙ Py}
    (hψ : ψ' = ψ.symm) (hφx : φx' = φx.symm) (hφy : φy' = φy.symm)
    {Act₁ : 𝒞₁ → Sort*} (ev₁ : ∀ D, Act₁ D → (Q₁.obj D ⟶ D))
    (t₁ : ∀ D, Act₁ D → (T.obj (Px.obj D) ⟶ Px.obj D))
    (ht₁ : ∀ D (a : Act₁ D), t₁ D a = φx.hom.app D ≫ Px.map (ev₁ D a))
    {Act₂ : 𝒞₂ → Sort*} (ev₂ : ∀ D, Act₂ D → (Q₂.obj D ⟶ D))
    (t₂ : ∀ D, Act₂ D → (T.obj (Py.obj D) ⟶ Py.obj D))
    (ht₂ : ∀ D (a : Act₂ D), t₂ D a = φy.hom.app D ≫ Py.map (ev₂ D a))
    (C : 𝒞₂) (act : Act₂ C) (act₁ : Act₁ (M.obj C))
    (hact : ev₁ _ act₁ = ψ.hom.app C ≫ M.map (ev₂ C act)) :
    t₁ (M.obj C) act₁ ≫ e.inv.app C = T.map (e.inv.app C) ≫ t₂ C act := by
  subst hψ hφx hφy
  have hp := hvert C
  simp only [Iso.symm_hom] at hp
  have hinv : φx.hom.app (M.obj C) ≫ Px.map (ψ.hom.app C) ≫ e.inv.app (Q₂.obj C) =
      T.map (e.inv.app C) ≫ φy.hom.app C := by
    have h1 : (φx.hom.app (M.obj C) ≫ Px.map (ψ.hom.app C) ≫ e.inv.app (Q₂.obj C)) ≫
        (e.hom.app (Q₂.obj C) ≫ Px.map (ψ.inv.app C) ≫ φx.inv.app (M.obj C)) = 𝟙 _ := by
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
      rw [← Px.map_comp_assoc, Iso.hom_inv_id_app]
      simp
    have h2 : (φy.inv.app C ≫ T.map (e.hom.app C)) ≫ (T.map (e.inv.app C) ≫ φy.hom.app C) =
        𝟙 _ := by
      rw [Category.assoc, ← T.map_comp_assoc, Iso.hom_inv_id_app, T.map_id, Category.id_comp,
        Iso.inv_hom_id_app]
    rw [hp] at h1
    calc _ = (φx.hom.app (M.obj C) ≫ Px.map (ψ.hom.app C) ≫ e.inv.app (Q₂.obj C)) ≫
          (φy.inv.app C ≫ T.map (e.hom.app C)) ≫ (T.map (e.inv.app C) ≫ φy.hom.app C) := by
          rw [h2]
          simp
      _ = _ := by
          simp only [Category.assoc] at h1 ⊢
          rw [reassoc_of% h1]
  rw [ht₁, ht₂, hact]
  have hN := e.inv.naturality (ev₂ C act)
  simp only [Functor.comp_map] at hN
  rw [Px.map_comp, Category.assoc, Category.assoc, hN, reassoc_of% hinv]

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Point

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
  (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
  (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)

/-- The maps `L(s_σ)^*(C[n]) ≅ (L(s_σ)^* C)[n] ⟶ C[n]` induced on the shifted complex `C[n]` by
maps `act σ hσ : L(s_σ)^* C ⟶ C`: the commutation of the derived pullback with the shift,
followed by the shift of `act σ hσ`. -/
def shiftedActionMaps
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C) (n : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (C⟦n⟧) ⟶ C⟦n⟧ :=
  (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).commShiftIso n).hom.app C ≫ (act σ hσ) ⟦n⟧'

/-- The semilinear transport of a shifted complex, for the shifted maps, is the shift of the
semilinear transport. -/
theorem pointStalkSemilinearTransport_shift
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C) (n : ℤ)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (C⟦n⟧) ⟶ C⟦n⟧)
    (hact : act' σ hσ = (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).commShiftIso n).hom.app C ≫
      (act σ hσ) ⟦n⟧') :
    pointStalkSemilinearTransport Λ (C⟦n⟧) act' x σ hσ τ hx ≫
        (L((x)^*⟦Λ⟧).commShiftIso n).hom.app C =
      L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map ((L((x)^*⟦Λ⟧).commShiftIso n).hom.app C) ≫
        (L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).commShiftIso n).hom.app (L((x)^*⟦Λ⟧).obj C) ≫
        (pointStalkSemilinearTransport Λ C act x σ hσ τ hx) ⟦n⟧' :=
  transport_family_shift L((x)^*⟦Λ⟧) L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧)
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧) (pullbackSquareComparison Λ (CommSq.mk hx)).hom
    (Act := fun D => ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp ι = ι), L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj D ⟶ D)
    (fun _ a => a σ hσ) (fun D a => pointStalkSemilinearTransport Λ D a x σ hσ τ hx)
    (fun D a => pointStalkSemilinearTransport_eq Λ D a x σ hσ τ hx) C act n act' hact

/-- **Shift equivariance of the stalk action**: the shift compatibility of the stalk coefficient
complexes intertwines the action of the shifted maps on `C[n]` with the shift of the action on
`C`. -/
theorem pointStalkAction_shift
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C) (n : ℤ)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (C⟦n⟧) ⟶ C⟦n⟧)
    (hact : act' σ hσ = (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).commShiftIso n).hom.app C ≫
      (act σ hσ) ⟦n⟧') :
    pointStalkAction Λ f (C⟦n⟧) act' x σ hσ τ hx ≫ (pointStalkShiftIso Λ f C x n).hom =
      (pointStalkShiftIso Λ f C x n).hom ≫ (pointStalkAction Λ f C act x σ hσ τ hx) ⟦n⟧' := by
  rw [pointStalkAction_eq_transport, pointStalkAction_eq_transport]
  exact adjointSemilinearEndo_shift_of_comp
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧)
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor n _ _ _
    (pointStalkSemilinearTransport_shift Λ x σ hσ τ hx C act n act' hact)

/-- **Shift equivariance of the stalk cohomology**: the identification of the stalk cohomology of
`C[a]` in degree `n` with that of `C` in degree `a + n` intertwines the actions. -/
theorem pointStalkCohomologyShiftIso_hom_comm
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C) (a n n' : ℤ) (h : a + n = n')
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (C⟦a⟧) ⟶ C⟦a⟧)
    (hact : act' σ hσ = (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).commShiftIso a).hom.app C ≫
      (act σ hσ) ⟦a⟧') :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointStalkAction Λ f (C⟦a⟧) act' x σ hσ τ hx) ≫
        (pointStalkCohomologyShiftIso Λ f C x a n n' h).hom =
      (pointStalkCohomologyShiftIso Λ f C x a n n' h).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n').map
          (pointStalkAction Λ f C act x σ hσ τ hx) := by
  have h₁ := pointStalkAction_shift Λ x σ hσ τ hx C act a act' hact
  have h₂ := (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).shiftIso_hom_naturality
    a n n' h (pointStalkAction Λ f C act x σ hσ τ hx)
  exact comp_trans_hom_comm
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).mapIso
      (pointStalkShiftIso Λ f C x a))
    (((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).shiftIso a n n' h).app
      (pointStalkComplex Λ f C x))
    (((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map_comp _ _).symm.trans
      ((congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map h₁).trans
        ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map_comp _ _))) h₂

/-- **Equivariance of the stalk cohomology along an isomorphism**: an isomorphism of complexes
intertwining the semilinear maps for `σ` intertwines the actions on stalk cohomology. -/
theorem pointStalkCohomologyMapIso_hom_comm
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))} (e : C ≅ C')
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    (w : act σ hσ ≫ e.hom = L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map e.hom ≫ act' σ hσ)
    (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointStalkAction Λ f C act x σ hσ τ hx) ≫ (pointStalkCohomologyMapIso Λ f e x n).hom =
      (pointStalkCohomologyMapIso Λ f e x n).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (pointStalkAction Λ f C' act' x σ hσ τ hx) := by
  dsimp only [pointStalkCohomologyMapIso, Functor.mapIso_hom]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
    (pointStalkAction_naturality Λ x σ hσ τ hx act act' e.hom w)

/-- `pointStalkCohomologyShiftIso_hom_comm` for the maps `shiftedActionMaps` on `C[a]`. -/
theorem pointStalkCohomologyShiftIso_hom_comm_shiftedActionMaps
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C) (a n n' : ℤ) (h : a + n = n') :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointStalkAction Λ f (C⟦a⟧) (shiftedActionMaps Λ C act a) x σ hσ τ hx) ≫
        (pointStalkCohomologyShiftIso Λ f C x a n n' h).hom =
      (pointStalkCohomologyShiftIso Λ f C x a n n' h).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n').map
          (pointStalkAction Λ f C act x σ hσ τ hx) :=
  pointStalkCohomologyShiftIso_hom_comm Λ x σ hσ τ hx C act a n n' h _ rfl

end Point

section Pullback

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (m : strictChartSpecial ι f₁ ⟶ strictChartSpecial ι f₂)
  (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
  (sq : CommSq m (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialGalois f₂ σ hσ) m)
  (C : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f₂)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι f₂))))
  (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).obj C ⟶ C)
  (act₁ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj (L((m)^*⟦Λ⟧).obj C) ⟶ L((m)^*⟦Λ⟧).obj C)
  (hact : act₁ σ hσ = (pullbackSquareComparison Λ sq).hom.app C ≫ L((m)^*⟦Λ⟧).map (act σ hσ))
  {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f₁)
  (y : Spec (.of F) ⟶ strictChartSpecial ι f₂) (h : x ≫ m = y) (τ : F →+* F)
  (hx : x ≫ strictChartSpecialGalois f₁ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
  (hy : y ≫ strictChartSpecialGalois f₂ σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ y)

/-- The maps `L(s_σ)^* Lm^* C ⟶ Lm^* L(s_σ)^* C ⟶ Lm^* C` induced on the pullback `Lm^* C` by
maps `act σ hσ : L(s_σ)^* C ⟶ C`, for squares `m ≫ s_σ = s_σ ≫ m`: the comparison
`pullbackSquareComparison` of the square, followed by `Lm^*` of `act σ hσ`. -/
def pulledBackActionMaps
    (sqs : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      CommSq m (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialGalois f₂ σ hσ) m)
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f₂)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f₂))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj (L((m)^*⟦Λ⟧).obj C) ⟶ L((m)^*⟦Λ⟧).obj C :=
  (pullbackSquareComparison Λ (sqs σ hσ)).hom.app C ≫ L((m)^*⟦Λ⟧).map (act σ hσ)

include hact in
/-- The semilinear transport at `x` of the pullback `Lm^* C`, for the maps induced through the
pullback comparison, corresponds to the semilinear transport of `C` at `y = x ≫ m`. -/
theorem pointStalkSemilinearTransport_pullback :
    pointStalkSemilinearTransport Λ (L((m)^*⟦Λ⟧).obj C) act₁ x σ hσ τ hx ≫
        (leftDerivedUpperStarCompOfEq Λ h).inv.app C =
      L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ h).inv.app C) ≫
        pointStalkSemilinearTransport Λ C act y σ hσ τ hy :=
  transport_family_pullback
    (fun K => pullbackSquareComparison_hom_app_paste_of_eq Λ (CommSq.mk hx).flip sq.flip h h
      (CommSq.mk hy).flip K)
    (CondensedRing.pullbackSquareComparison_flip Λ sq)
    (CondensedRing.pullbackSquareComparison_flip Λ (CommSq.mk hx))
    (CondensedRing.pullbackSquareComparison_flip Λ (CommSq.mk hy))
    (Act₁ := fun D => ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp ι = ι), L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj D ⟶ D)
    (fun _ a => a σ hσ) (fun D a => pointStalkSemilinearTransport Λ D a x σ hσ τ hx)
    (fun D a => pointStalkSemilinearTransport_eq Λ D a x σ hσ τ hx)
    (Act₂ := fun D => ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp ι = ι), L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧).obj D ⟶ D)
    (fun _ a => a σ hσ) (fun D a => pointStalkSemilinearTransport Λ D a y σ hσ τ hy)
    (fun D a => pointStalkSemilinearTransport_eq Λ D a y σ hσ τ hy) C act act₁ hact

include hact in
/-- **Pullback equivariance of the stalk action**: the identification of the stalk coefficient
complex of `Lm^* C` at `x` with that of `C` at `y = x ≫ m` intertwines the action of the maps
induced through the pullback comparison with the action of `act`. -/
theorem pointStalkAction_pullback :
    pointStalkAction Λ f₁ (L((m)^*⟦Λ⟧).obj C) act₁ x σ hσ τ hx ≫
        pointComplexMap Λ ((leftDerivedUpperStarCompOfEq Λ h).inv.app C) =
      pointComplexMap Λ ((leftDerivedUpperStarCompOfEq Λ h).inv.app C) ≫
        pointStalkAction Λ f₂ C act y σ hσ τ hy :=
  ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map_comp _ _).symm.trans
    ((congrArg (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
      (adjointSemilinearEndo_naturality
        (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧)
        (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom
        ((leftDerivedUpperStarCompOfEq Λ h).inv.app C)
        (pointStalkSemilinearTransport Λ (L((m)^*⟦Λ⟧).obj C) act₁ x σ hσ τ hx)
        (pointStalkSemilinearTransport Λ C act y σ hσ τ hy)
        (pointStalkSemilinearTransport_pullback Λ m σ hσ sq C act act₁ hact x y h τ hx hy))).trans
      ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map_comp _ _))

include hact in
/-- **Pullback equivariance of the stalk cohomology**: the identification of the stalk cohomology
of `Lm^* C` at `x` with that of `C` at `y = x ≫ m` intertwines the actions. -/
theorem pointStalkCohomologyPullbackIso_hom_comm (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointStalkAction Λ f₁ (L((m)^*⟦Λ⟧).obj C) act₁ x σ hσ τ hx) ≫
        (pointStalkCohomologyPullbackIso Λ f₁ f₂ m C x y h n).hom =
      (pointStalkCohomologyPullbackIso Λ f₁ f₂ m C x y h n).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (pointStalkAction Λ f₂ C act y σ hσ τ hy) := by
  dsimp only [pointStalkCohomologyPullbackIso, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
    (pointStalkAction_pullback Λ m σ hσ sq C act act₁ hact x y h τ hx hy)

/-- `pointStalkCohomologyPullbackIso_hom_comm` for the maps `pulledBackActionMaps` on `Lm^* C`. -/
theorem pointStalkCohomologyPullbackIso_hom_comm_pulledBackActionMaps
    (sqs : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      CommSq m (strictChartSpecialGalois f₁ σ hσ) (strictChartSpecialGalois f₂ σ hσ) m)
    (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointStalkAction Λ f₁ (L((m)^*⟦Λ⟧).obj C) (pulledBackActionMaps Λ m sqs C act)
          x σ hσ τ hx) ≫
        (pointStalkCohomologyPullbackIso Λ f₁ f₂ m C x y h n).hom =
      (pointStalkCohomologyPullbackIso Λ f₁ f₂ m C x y h n).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (pointStalkAction Λ f₂ C act y σ hσ τ hy) :=
  pointStalkCohomologyPullbackIso_hom_comm Λ m σ hσ (sqs σ hσ) C act _ rfl x y h τ hx hy n

end Pullback

end Langlands.Henniart.Laumon
