import Langlands.Correspondence.Laumon.InfiniteFourierGenericSectionsHom
import Langlands.Correspondence.Laumon.FieldSectionsMonodromyLinear
import Langlands.Correspondence.Laumon.InfinityMonodromyBaseChange

/-!
# Sections over the geometric generic point and the generic monodromy

Let `b : Spec K ⟶ X` be a morphism of schemes, `Ω` a separable closure of `K`,
`γ : Spec Ω ⟶ X` with `q ≫ b = γ` for `q : Spec Ω ⟶ Spec K`, and `M` a complex on `X` with
`ℚ̄_ℓ`-coefficients. For a lisse sheaf `G` on `Spec K` with `Hⁿ(Lb^* M) ≅ G`, morphisms
`Lπ^*(Λ[-n]) ⟶ Lγ^* M` on `Spec Ω` are identified with the stalk of `G` at the geometric point
(`fieldBaseChangeMonodromyHom`): compose with `Lγ^* M ≅ Lq^* Lb^* M` and apply
`fieldSectionsMonodromyHom`. The identification is bijective, additive, `ℚ̄_ℓ`-linear and carries
the canonical action of `Spec σ` over `X` to the monodromy action of `σ ∈ Gal(Ω/K)`.

For the Fourier transform `M = FTψ(K)` on `A'`, `b` the punctured trait at `∞'` and `γ` the
geometric generic point of `A'` at `∞'`, the sheaf `G` is the pullback of `𝓗ⁿ(FTψ K)` to the
punctured trait at `∞'` (`infiniteFourierMonodromyHom`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] CategoryTheory.catToReflQuiver

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [local instance 30000] AlgebraicGeometry.ProEtale.CondensedRing.monoidal_upperStar

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section BaseChange

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

variable {Y Y' S S₀ : Scheme.{u}}

/-- **Transport commutes with changing the base**, in the direction of the composition
isomorphism `L(a ≫ b)^* C₀ ≅ La^* Lb^* C₀`. -/
theorem schemeSectionsTransport_comp_compOfEq_hom (φ : Y' ⟶ Y) {a : Y ⟶ S} {a' : Y' ⟶ S}
    (h : φ ≫ a = a') (b : S ⟶ S₀) {ab : Y ⟶ S₀} {a'b : Y' ⟶ S₀} (hab : a ≫ b = ab)
    (ha'b : a' ≫ b = a'b) (h₂ : φ ≫ ab = a'b) (n : ℤ) {C₀ : DΛ[Λ, S₀]}
    (w : schemeSectionsUnit Λ Y n ⟶ L((ab)^*⟦Λ⟧).obj C₀) :
    schemeSectionsTransport Λ φ h n (w ≫ (leftDerivedUpperStarCompOfEq Λ hab).hom.app C₀) =
      schemeSectionsTransport Λ φ h₂ n w ≫ (leftDerivedUpperStarCompOfEq Λ ha'b).hom.app C₀ := by
  have e := schemeSectionsTransport_comp_compOfEq Λ φ h b hab ha'b h₂ n
    (w ≫ (leftDerivedUpperStarCompOfEq Λ hab).hom.app C₀)
  rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at e
  rw [← e, Category.assoc, Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

end BaseChange

section Adic

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

/-- `Hⁿ(Lb^* M) ≅ b^* H` for an `ℓ`-adic sheaf `H` with `Hⁿ(M) ≅ H`, through the equivalence of
`ℓ`-adic sheaves with module objects: `Hⁿ` commutes with the derived pullback
(`leftDerivedUpperStarHomologyIso`), and the pullback commutes with the equivalence
(`adicUpperStarCompCondensedModIso`). -/
def homologyUpperStarAdicIso {X Z : Scheme.{u}} (b : Z ⟶ X) (n : ℤ) (M : DΛ[Λℓ, X])
    (H : AdicSheaf ℓ X)
    (ψ : (DerivedCategory.homologyFunctor _ n).obj M ≅
      (adicSheafEquivCondensedMod ℓ X).functor.obj H) :
    (DerivedCategory.homologyFunctor _ n).obj (L((b)^*⟦Λℓ⟧).obj M) ≅
      (adicSheafEquivCondensedMod ℓ Z).functor.obj ((b)^*ᵃ[ℓ].obj H) :=
  ((leftDerivedUpperStarHomologyIso Λℓ b n).app M).symm ≪≫ (b)^*⟦Λℓ⟧.mapIso ψ ≪≫
    ((adicUpperStarCompCondensedModIso ℓ b).app H).symm

end Adic

section Field

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] {X : Scheme.{u}}

/-- The identification of morphisms `u : Lπ^*(Λ[-n]) ⟶ Lγ^* M` on `Spec Ω`, for `γ = q ≫ b`,
with the stalk of a lisse sheaf `G` on `Spec K` with `φ : Hⁿ(Lb^* M) ≅ G`: compose with
`Lγ^* M ≅ Lq^* Lb^* M` and apply `fieldSectionsMonodromyHom`. -/
def fieldBaseChangeMonodromyHom (b : Spec (.of K) ⟶ X) {γ : Spec (.of Ω) ⟶ X}
    (h : specFieldMap K Ω ≫ b = γ) (M : DΛ[Λℓ, X]) (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj (L((b)^*⟦Λℓ⟧).obj M) ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((γ)^*⟦Λℓ⟧).obj M) :
    (adicGlobalSectionsModule ℓ (Spec (.of (AlgebraicClosure Ω)))).obj
      ((fieldGeometricPoint K Ω)^*ᵃ[ℓ].obj G.obj) :=
  fieldSectionsMonodromyHom ℓ K Ω (L((b)^*⟦Λℓ⟧).obj M) G n φ
    (u ≫ (leftDerivedUpperStarCompOfEq Λℓ h).hom.app M)

/-- `fieldBaseChangeMonodromyHom` is bijective. -/
theorem bijective_fieldBaseChangeMonodromyHom (b : Spec (.of K) ⟶ X) {γ : Spec (.of Ω) ⟶ X}
    (h : specFieldMap K Ω ≫ b = γ) (M : DΛ[Λℓ, X]) (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj (L((b)^*⟦Λℓ⟧).obj M) ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) :
    Function.Bijective (fieldBaseChangeMonodromyHom ℓ K Ω b h M G n φ) :=
  (bijective_fieldSectionsMonodromyHom ℓ K Ω (L((b)^*⟦Λℓ⟧).obj M) G n φ).comp
    (bijective_comp_iso_hom ((leftDerivedUpperStarCompOfEq Λℓ h).app M))

/-- **Equivariance.** `fieldBaseChangeMonodromyHom` carries the canonical action of `Spec σ`
over `X` to the monodromy action of `σ ∈ Gal(Ω/K)` on the stalk of `G`. -/
theorem fieldBaseChangeMonodromyHom_fieldMonodromy (b : Spec (.of K) ⟶ X)
    {γ : Spec (.of Ω) ⟶ X} (h : specFieldMap K Ω ≫ b = γ) (M : DΛ[Λℓ, X])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj (L((b)^*⟦Λℓ⟧).obj M) ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) (σ : Gal(Ω/K))
    (hγ : Spec.map (CommRingCat.ofHom (σ).toRingHom) ≫ γ = γ)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((γ)^*⟦Λℓ⟧).obj M) :
    fieldBaseChangeMonodromyHom ℓ K Ω b h M G n φ
        (schemeSectionsTransport Λℓ (Spec.map (CommRingCat.ofHom (σ).toRingHom)) hγ n u) =
      fieldMonodromy ℓ K Ω G σ (fieldBaseChangeMonodromyHom ℓ K Ω b h M G n φ u) := by
  have e := schemeSectionsTransport_comp_compOfEq_hom Λℓ
    (Spec.map (CommRingCat.ofHom (σ).toRingHom)) (specMap_algEquiv_comp_specFieldMap σ) b h h hγ
    n u
  unfold fieldBaseChangeMonodromyHom
  rw [← e]
  exact fieldSectionsMonodromyHom_fieldMonodromy ℓ K Ω (L((b)^*⟦Λℓ⟧).obj M) G n φ σ
    (u ≫ (leftDerivedUpperStarCompOfEq Λℓ h).hom.app M)

/-- `fieldBaseChangeMonodromyHom` is additive. -/
theorem fieldBaseChangeMonodromyHom_add (b : Spec (.of K) ⟶ X) {γ : Spec (.of Ω) ⟶ X}
    (h : specFieldMap K Ω ≫ b = γ) (M : DΛ[Λℓ, X]) (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj (L((b)^*⟦Λℓ⟧).obj M) ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
    (u u' : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((γ)^*⟦Λℓ⟧).obj M) :
    fieldBaseChangeMonodromyHom ℓ K Ω b h M G n φ (u + u') =
      fieldBaseChangeMonodromyHom ℓ K Ω b h M G n φ u +
        fieldBaseChangeMonodromyHom ℓ K Ω b h M G n φ u' := by
  unfold fieldBaseChangeMonodromyHom
  rw [Preadditive.add_comp]
  exact fieldSectionsMonodromyHom_add ℓ K Ω (L((b)^*⟦Λℓ⟧).obj M) G n φ _ _

omit [IsSepClosure K Ω] in
/-- **Scalars.** `fieldBaseChangeMonodromyHom` carries the precomposition with the multiplication
by `c ∈ ℚ̄_ℓ` on `Lπ^*(Λ[-n])` to the multiplication by `c` on the stalk. -/
theorem fieldBaseChangeMonodromyHom_smul (b : Spec (.of K) ⟶ X) {γ : Spec (.of Ω) ⟶ X}
    (h : specFieldMap K Ω ≫ b = γ) (M : DΛ[Λℓ, X]) (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj (L((b)^*⟦Λℓ⟧).obj M) ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) (c : PadicAlgCl ℓ)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((γ)^*⟦Λℓ⟧).obj M) :
    fieldBaseChangeMonodromyHom ℓ K Ω b h M G n φ
        (pointUnitScalar (F := Ω) n (Profinite.PadicAlgCl.constRingHom ℓ c) ≫ u) =
      c • fieldBaseChangeMonodromyHom ℓ K Ω b h M G n φ u := by
  unfold fieldBaseChangeMonodromyHom
  rw [Category.assoc]
  exact fieldSectionsMonodromyHom_smul ℓ K Ω (L((b)^*⟦Λℓ⟧).obj M) G n φ c _

end Field

section Fourier

/-- The geometric generic point of `A'` at `∞'` factors through the punctured trait at `∞'`. -/
theorem specFieldMap_comp_puncturedEndToLine_infinity (k : Type u) [Field k] :
    specFieldMap (endField k) (endGenericClosure k) ≫ puncturedEndToLine k .infinity =
      infiniteFourierGenericToLine k :=
  rfl

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

set_option quotPrecheck false in
local notation "M∞" => ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj

/-- `Hⁿ` of the restriction of `FTψ(K)` to the punctured trait at `∞'`, as the module object of
the lisse sheaf `infinityEndLisseSheaf`. -/
def infiniteFourierEndHomologyIso (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).obj (L((puncturedEndToLine k .infinity)^*⟦Λℓ⟧).obj M∞) ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of (endField k)))).functor.obj
        (infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) n).obj :=
  homologyUpperStarAdicIso (puncturedEndToLine k .infinity) n M∞
    (curveCohomologySheaf ℓ (fourierLine k).left ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) n)
    ((adicSheafEquivCondensedMod ℓ (fourierLine k).left).counitIso.app
      ((DerivedCategory.homologyFunctor _ n).obj M∞)).symm

/-- The identification of morphisms `Lπ^*(Λ[-n]) ⟶ Lγ^* FTψ(K)` on `Spec Ω_s`, for `γ` the
geometric generic point of `A'` at `∞'`, with the generic monodromy at `∞'` of `FTψ(K)`. -/
def infiniteFourierMonodromyHom (n : ℤ) :
    (schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((infiniteFourierGenericToLine k)^*⟦Λℓ⟧).obj M∞) →
    (adicGlobalSectionsModule ℓ (Spec (.of (AlgebraicClosure (endGenericClosure k))))).obj
      ((fieldGeometricPoint (endField k) (endGenericClosure k))^*ᵃ[ℓ].obj
        (infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) n).obj) :=
  fieldBaseChangeMonodromyHom ℓ (endField k) (endGenericClosure k) (puncturedEndToLine k .infinity)
    (specFieldMap_comp_puncturedEndToLine_infinity k) M∞
    (infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) n) n
    (infiniteFourierEndHomologyIso ℓ ψ K n)

/-- `infiniteFourierMonodromyHom` is bijective. -/
theorem bijective_infiniteFourierMonodromyHom (n : ℤ) :
    Function.Bijective (infiniteFourierMonodromyHom ℓ ψ K n) :=
  bijective_fieldBaseChangeMonodromyHom ℓ _ _ _ _ _ _ n _

/-- **Equivariance.** `infiniteFourierMonodromyHom` carries the canonical action of `Spec σ`
over `A'` to the monodromy action of `σ`. -/
theorem infiniteFourierMonodromyHom_fieldMonodromy (n : ℤ)
    (σ : Gal(endGenericClosure k/endField k))
    (u : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((infiniteFourierGenericToLine k)^*⟦Λℓ⟧).obj M∞) :
    infiniteFourierMonodromyHom ℓ ψ K n
        (schemeSectionsTransport Λℓ (Spec.map (CommRingCat.ofHom (σ).toRingHom))
          (infiniteFourierGenericToLine_galois k σ) n u) =
      fieldMonodromy ℓ (endField k) (endGenericClosure k)
        (infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) n) σ
        (infiniteFourierMonodromyHom ℓ ψ K n u) :=
  fieldBaseChangeMonodromyHom_fieldMonodromy ℓ _ _ _ _ _ _ n _ σ _ u

/-- `infiniteFourierMonodromyHom` is additive. -/
theorem infiniteFourierMonodromyHom_add (n : ℤ)
    (u u' : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((infiniteFourierGenericToLine k)^*⟦Λℓ⟧).obj M∞) :
    infiniteFourierMonodromyHom ℓ ψ K n (u + u') =
      infiniteFourierMonodromyHom ℓ ψ K n u + infiniteFourierMonodromyHom ℓ ψ K n u' :=
  fieldBaseChangeMonodromyHom_add ℓ _ _ _ _ _ _ n _ u u'

/-- **Scalars.** `infiniteFourierMonodromyHom` carries the precomposition with the multiplication
by `c ∈ ℚ̄_ℓ` to the multiplication by `c`. -/
theorem infiniteFourierMonodromyHom_smul (n : ℤ) (c : PadicAlgCl ℓ)
    (u : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((infiniteFourierGenericToLine k)^*⟦Λℓ⟧).obj M∞) :
    infiniteFourierMonodromyHom ℓ ψ K n
        (pointUnitScalar (F := endGenericClosure k) n (Profinite.PadicAlgCl.constRingHom ℓ c) ≫
          u) =
      c • infiniteFourierMonodromyHom ℓ ψ K n u :=
  fieldBaseChangeMonodromyHom_smul ℓ _ _ _ _ _ _ n _ c u

end Fourier

end Langlands.Henniart.Laumon
