import Langlands.Correspondence.Laumon.InfiniteFourierFieldSectionsHom

/-!
# Naturality of the generic monodromy as morphisms on the geometric generic fibre

The identifications of morphisms `Lπ^*(Λ[-n]) ⟶ Lq^* C` on `Spec Ω` with the stalk of a lisse
sheaf `G` on `Spec K` (`fieldSectionsMonodromyHom`, `fieldBaseChangeMonodromyHom`), and of
morphisms on the geometric generic fibre of the identity chart of the henselian trait with
morphisms on `Spec Ω_s` (`genericToStrictGenericHom`), are natural: in the complex, and in the
lisse sheaf together with its identification `Hⁿ(C) ≅ G`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section Paste

variable {𝒞 : Type*} [Category 𝒞]

/-- Pasting two commutative squares after a common first arrow. -/
theorem comp_comp_comp_eq_of_squares {P A A' B B' D D' : 𝒞} (w : P ⟶ A) (x : A ⟶ A')
    (i : A ⟶ B) (i' : A' ⟶ B') (z : B ⟶ B') (j : B ⟶ D) (j' : B' ⟶ D') (y : D ⟶ D')
    (h₁ : x ≫ i' = i ≫ z) (h₂ : z ≫ j' = j ≫ y) :
    ((w ≫ x) ≫ i') ≫ j' = ((w ≫ i) ≫ j) ≫ y := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂]

end Paste

section Transport

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {Y Y' S : Scheme.{u}}

/-- Transport is natural in the complex. -/
theorem schemeSectionsTransport_comp_map (φ : Y' ⟶ Y) {a : Y ⟶ S} {a' : Y' ⟶ S}
    (h : φ ≫ a = a') (n : ℤ) {C C' : DΛ[Λ, S]} (f : C ⟶ C')
    (w : schemeSectionsUnit Λ Y n ⟶ L((a)^*⟦Λ⟧).obj C) :
    schemeSectionsTransport Λ φ h n (w ≫ L((a)^*⟦Λ⟧).map f) =
      schemeSectionsTransport Λ φ h n w ≫ L((a')^*⟦Λ⟧).map f := by
  have e : L((φ)^*⟦Λ⟧).map (L((a)^*⟦Λ⟧).map f) ≫ (leftDerivedUpperStarCompOfEq Λ h).inv.app C' =
      (leftDerivedUpperStarCompOfEq Λ h).inv.app C ≫ L((a')^*⟦Λ⟧).map f :=
    (leftDerivedUpperStarCompOfEq Λ h).inv.naturality f
  rw [schemeSectionsTransport, schemeSectionsTransport, schemeSectionsRestrict_comp, Category.assoc,
    e, Category.assoc]

end Transport

section SepClosed

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

variable {F : Type u} [Field F] [IsSepClosed F] {T : Scheme.{u}} (x : Spec (.of F) ⟶ T) (n : ℤ)

omit [IsSepClosed F] in
/-- `sepClosedSectionsHomology` is natural in the complex. -/
theorem sepClosedSectionsHomology_comp_map {N N' : DΛ[Λℓ, T]} (f : N ⟶ N')
    (v : schemeSectionsUnit Λℓ (Spec (.of F)) n ⟶ L((x)^*⟦Λℓ⟧).obj N) :
    sepClosedSectionsHomology ℓ x n N' (v ≫ L((x)^*⟦Λℓ⟧).map f) =
      sepClosedSectionsHomology ℓ x n N v ≫
        (x)^*⟦Λℓ⟧.map ((DerivedCategory.homologyFunctor _ n).map f) := by
  have e : (DerivedCategory.homologyFunctor _ n).map (L((x)^*⟦Λℓ⟧).map f) ≫
        (leftDerivedUpperStarHomologyIso Λℓ x n).inv.app N' =
      (leftDerivedUpperStarHomologyIso Λℓ x n).inv.app N ≫
        (x)^*⟦Λℓ⟧.map ((DerivedCategory.homologyFunctor _ n).map f) :=
    (leftDerivedUpperStarHomologyIso Λℓ x n).inv.naturality f
  rw [sepClosedSectionsHomology, sepClosedSectionsHomology, Functor.map_comp, Category.assoc,
    Category.assoc, e]
  simp only [Category.assoc]

end SepClosed

section Adic

variable {ℓ : ℕ} [Fact ℓ.Prime] {S T : Scheme.{u}}

/-- `adicSectionOfCondensedSection` is natural in the `ℓ`-adic sheaf. -/
theorem adicSectionOfCondensedSection_comp_map (x : S ⟶ T) {H H' : AdicSheaf ℓ T} (g : H ⟶ H')
    (s : 𝟙ₘ ⟶ (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
      ((adicSheafEquivCondensedMod ℓ T).functor.obj H)) :
    adicSectionOfCondensedSection x H'
        (s ≫ (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map
          ((adicSheafEquivCondensedMod ℓ T).functor.map g)) =
      adicSectionOfCondensedSection x H s ≫ (x)^*ᵃ[ℓ].map g := by
  have e := condensedSectionOfAdicSection_comp_map x g (adicSectionOfCondensedSection x H s)
  rw [condensedSectionOfAdicSection_adicSectionOfCondensedSection] at e
  rw [e, adicSectionOfCondensedSection_condensedSectionOfAdicSection]

end Adic

section Field

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

omit [IsSepClosure K Ω] in
/-- The global section of `t ≫ x̄^* h`, for a morphism `h : G ⟶ G'` of lisse sheaves on `Spec K`
and the geometric point `x̄`, is the image of the global section of `t` under the stalk map of
`h`. -/
theorem adicGlobalSectionOfHom_comp_lisseStalkMap {G G' : LisseSheaf ℓ (Spec (.of K))}
    (h : G ⟶ G')
    (t : AdicSheaf.unit ℓ (Spec (.of (AlgebraicClosure Ω))) ⟶
      (fieldGeometricPoint K Ω)^*ᵃ[ℓ].obj G.obj) :
    adicGlobalSectionOfHom (t ≫ (fieldGeometricPoint K Ω)^*ᵃ[ℓ].map h.hom) =
      lisseStalkMap ℓ K Ω h (adicGlobalSectionOfHom t) := by
  rw [adicGlobalSectionOfHom, adicGlobalSectionOfHom, globalSectionOfModHom_comp]
  rfl

omit [IsSepClosure K Ω] in
/-- **Naturality of `fieldSectionsMonodromyHom`.** For `f : C ⟶ C'` and a morphism `h : G ⟶ G'`
of lisse sheaves compatible with the identifications `φ : Hⁿ(C) ≅ G` and `φ' : Hⁿ(C') ≅ G'`,
composing with `Lq^* f` corresponds to the stalk map of `h`. -/
theorem fieldSectionsMonodromyHom_comp_map {C C' : DΛ[Λℓ, Spec (.of K)]} (f : C ⟶ C')
    {G G' : LisseSheaf ℓ (Spec (.of K))} (h : G ⟶ G') (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
    (φ' : (DerivedCategory.homologyFunctor _ n).obj C' ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G'.obj)
    (hφ : (DerivedCategory.homologyFunctor _ n).map f ≫ φ'.hom =
      φ.hom ≫ (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.map h.hom)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    fieldSectionsMonodromyHom ℓ K Ω C' G' n φ' (u ≫ L((specFieldMap K Ω)^*⟦Λℓ⟧).map f) =
      lisseStalkMap ℓ K Ω h (fieldSectionsMonodromyHom ℓ K Ω C G n φ u) := by
  have e₁ : fieldSectionsCondensedSection ℓ K Ω C' G' n φ' (u ≫ L((specFieldMap K Ω)^*⟦Λℓ⟧).map f) =
      fieldSectionsCondensedSection ℓ K Ω C G n φ u ≫
        (fieldGeometricPoint' K Ω)^*⟦Λℓ⟧.map
          ((adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.map h.hom) := by
    rw [fieldSectionsCondensedSection, fieldSectionsCondensedSection,
      schemeSectionsTransport_comp_map, sepClosedSectionsHomology_comp_map, Category.assoc,
      Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp]
  rw [fieldSectionsMonodromyHom, fieldSectionsMonodromyHom, e₁,
    adicSectionOfCondensedSection_comp_map]
  exact adicGlobalSectionOfHom_comp_lisseStalkMap ℓ K Ω h _

/-- **Naturality of `fieldBaseChangeMonodromyHom`.** For `f : M ⟶ M'` and a morphism `h : G ⟶ G'`
of lisse sheaves compatible with `φ : Hⁿ(Lb^* M) ≅ G` and `φ' : Hⁿ(Lb^* M') ≅ G'`, composing
with `Lγ^* f` corresponds to the stalk map of `h`. -/
theorem fieldBaseChangeMonodromyHom_comp_map {X : Scheme.{u}} (b : Spec (.of K) ⟶ X)
    {γ : Spec (.of Ω) ⟶ X} (hb : specFieldMap K Ω ≫ b = γ) {M M' : DΛ[Λℓ, X]} (f : M ⟶ M')
    {G G' : LisseSheaf ℓ (Spec (.of K))} (h : G ⟶ G') (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj (L((b)^*⟦Λℓ⟧).obj M) ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
    (φ' : (DerivedCategory.homologyFunctor _ n).obj (L((b)^*⟦Λℓ⟧).obj M') ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G'.obj)
    (hφ : (DerivedCategory.homologyFunctor _ n).map (L((b)^*⟦Λℓ⟧).map f) ≫ φ'.hom =
      φ.hom ≫ (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.map h.hom)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((γ)^*⟦Λℓ⟧).obj M) :
    fieldBaseChangeMonodromyHom ℓ K Ω b hb M' G' n φ' (u ≫ L((γ)^*⟦Λℓ⟧).map f) =
      lisseStalkMap ℓ K Ω h (fieldBaseChangeMonodromyHom ℓ K Ω b hb M G n φ u) := by
  have e : L((γ)^*⟦Λℓ⟧).map f ≫ (leftDerivedUpperStarCompOfEq Λℓ hb).hom.app M' =
      (leftDerivedUpperStarCompOfEq Λℓ hb).hom.app M ≫
        L((specFieldMap K Ω)^*⟦Λℓ⟧).map (L((b)^*⟦Λℓ⟧).map f) :=
    (leftDerivedUpperStarCompOfEq Λℓ hb).hom.naturality f
  rw [fieldBaseChangeMonodromyHom, fieldBaseChangeMonodromyHom, Category.assoc, e,
    ← Category.assoc]
  exact fieldSectionsMonodromyHom_comp_map ℓ K Ω (L((b)^*⟦Λℓ⟧).map f) h n φ φ' hφ _

end Field

section Adic

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

/-- `homologyUpperStarAdicIso` is natural: for `f : M ⟶ M'` and `g : H ⟶ H'` compatible with
`ψ : Hⁿ(M) ≅ H` and `ψ' : Hⁿ(M') ≅ H'`, the map `Hⁿ(Lb^* f)` corresponds to `b^* g`. -/
theorem homologyUpperStarAdicIso_naturality {X Z : Scheme.{u}} (b : Z ⟶ X) (n : ℤ)
    {M M' : DΛ[Λℓ, X]} (f : M ⟶ M') {H H' : AdicSheaf ℓ X} (g : H ⟶ H')
    (ψ : (DerivedCategory.homologyFunctor _ n).obj M ≅
      (adicSheafEquivCondensedMod ℓ X).functor.obj H)
    (ψ' : (DerivedCategory.homologyFunctor _ n).obj M' ≅
      (adicSheafEquivCondensedMod ℓ X).functor.obj H')
    (hψ : (DerivedCategory.homologyFunctor _ n).map f ≫ ψ'.hom =
      ψ.hom ≫ (adicSheafEquivCondensedMod ℓ X).functor.map g) :
    (DerivedCategory.homologyFunctor _ n).map (L((b)^*⟦Λℓ⟧).map f) ≫
        (homologyUpperStarAdicIso b n M' H' ψ').hom =
      (homologyUpperStarAdicIso b n M H ψ).hom ≫
        (adicSheafEquivCondensedMod ℓ Z).functor.map ((b)^*ᵃ[ℓ].map g) := by
  have e₁ : (DerivedCategory.homologyFunctor _ n).map (L((b)^*⟦Λℓ⟧).map f) ≫
        (leftDerivedUpperStarHomologyIso Λℓ b n).inv.app M' =
      (leftDerivedUpperStarHomologyIso Λℓ b n).inv.app M ≫
        (b)^*⟦Λℓ⟧.map ((DerivedCategory.homologyFunctor _ n).map f) :=
    (leftDerivedUpperStarHomologyIso Λℓ b n).inv.naturality f
  have e₂ : (b)^*⟦Λℓ⟧.map ((DerivedCategory.homologyFunctor _ n).map f) ≫ (b)^*⟦Λℓ⟧.map ψ'.hom =
      (b)^*⟦Λℓ⟧.map ψ.hom ≫ (b)^*⟦Λℓ⟧.map ((adicSheafEquivCondensedMod ℓ X).functor.map g) := by
    rw [← Functor.map_comp, hψ, Functor.map_comp]
  have e₃ : (b)^*⟦Λℓ⟧.map ((adicSheafEquivCondensedMod ℓ X).functor.map g) ≫
        (adicUpperStarCompCondensedModIso ℓ b).inv.app H' =
      (adicUpperStarCompCondensedModIso ℓ b).inv.app H ≫
        (adicSheafEquivCondensedMod ℓ Z).functor.map ((b)^*ᵃ[ℓ].map g) :=
    (adicUpperStarCompCondensedModIso ℓ b).inv.naturality g
  simp only [homologyUpperStarAdicIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, e₃]

end Adic

section IdentityChart

variable {k : Type u} [Field k]

local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "M₀" => traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "j₀" => fourierStrictGenericPoint k

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X₀ : Scheme.{u}} (b : Spec (.of (endRing k)) ⟶ X₀)

/-- **Naturality of `genericToStrictGenericHom` in the complex.** For `f : C ⟶ C'`, composing a
morphism on the geometric generic fibre with `Lε^* (Lb^* f)^nr` corresponds to composing its
image on `Spec Ω_s` with `L(j ≫ g)^* f`. -/
theorem genericToStrictGenericHom_comp_map {C C' : DΛ[Λ, X₀]} (f : C ⟶ C') (n : ℤ)
    (w : schemeSectionsUnit Λ (M₀).generic n ⟶
      L(((M₀).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι₀ f₀ (L((b)^*⟦Λ⟧).obj C))) :
    genericToStrictGenericHom Λ b C' n (w ≫ L(((M₀).ε)^*⟦Λ⟧).map
        (L((strictChartProjection ι₀ f₀)^*⟦Λ⟧).map (L((b)^*⟦Λ⟧).map f))) =
      genericToStrictGenericHom Λ b C n w ≫ L((j₀ ≫ fourierStrictTargetMap b)^*⟦Λ⟧).map f := by
  have e₁ : L(((M₀).ε)^*⟦Λ⟧).map
        (L((strictChartProjection ι₀ f₀)^*⟦Λ⟧).map (L((b)^*⟦Λ⟧).map f)) ≫
        (leftDerivedUpperStarCompOfEq Λ
          (rfl : (M₀).ε ≫ strictChartProjection ι₀ f₀ = (M₀).ε ≫ strictChartProjection ι₀ f₀)).inv.app
            (L((b)^*⟦Λ⟧).obj C') =
      (leftDerivedUpperStarCompOfEq Λ
          (rfl : (M₀).ε ≫ strictChartProjection ι₀ f₀ = (M₀).ε ≫ strictChartProjection ι₀ f₀)).inv.app
            (L((b)^*⟦Λ⟧).obj C) ≫
        L(((M₀).ε ≫ strictChartProjection ι₀ f₀)^*⟦Λ⟧).map (L((b)^*⟦Λ⟧).map f) :=
    (leftDerivedUpperStarCompOfEq Λ
      (rfl : (M₀).ε ≫ strictChartProjection ι₀ f₀ = (M₀).ε ≫ strictChartProjection ι₀ f₀)).inv.naturality
        (L((b)^*⟦Λ⟧).map f)
  have e₂ : L(((M₀).ε ≫ strictChartProjection ι₀ f₀)^*⟦Λ⟧).map (L((b)^*⟦Λ⟧).map f) ≫
        (leftDerivedUpperStarCompOfEq Λ (rfl : ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b =
          ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)).inv.app C' =
      (leftDerivedUpperStarCompOfEq Λ (rfl : ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b =
          ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)).inv.app C ≫
        L((((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)^*⟦Λ⟧).map f :=
    (leftDerivedUpperStarCompOfEq Λ (rfl : ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b =
      ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)).inv.naturality f
  have e := comp_comp_comp_eq_of_squares w _ _ _ _ _ _ _ e₁ e₂
  have h := (congrArg (schemeSectionsTransport Λ (finiteFourierTargetGenericFibreIso k).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_target b) n) e).trans
    (schemeSectionsTransport_comp_map Λ (finiteFourierTargetGenericFibreIso k).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_target b) n f _)
  delta genericToStrictGenericHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h

end IdentityChart

end Langlands.Henniart.Laumon
