import Langlands.Correspondence.Laumon.FieldMonodromyBaseChange
import Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport

/-!
# Monodromy of the pullback of a lisse sheaf along a map of fields

Let `φ : K →+* L` be a homomorphism of fields, `Ω` and `ΩL` separable closures of `K` and `L`, and
`ι : Ω →+* ΩL` a homomorphism extending `φ`. The stalk of an arithmetic lisse sheaf `G` on
`Spec K` at `Spec Ω̄ → Spec K` is identified with the stalk of its pullback along
`Spec φ : Spec L → Spec K` at `Spec Ω̄_L → Spec L` (`fieldMonodromyPullback`), naturally in `G`
(`fieldMonodromyPullback_naturality`), and the identification intertwines `σ ∈ Gal(Ω/K)` with
every `τ ∈ Gal(ΩL/L)` such that `ι ∘ σ = τ ∘ ι` (`fieldMonodromyPullback_commutes`). This is
inverse image along `Spec L → Spec K` corresponding to restriction of Galois modules
(Laumon 1987, (2.1.2)–(2.1.2.1)); for `φ = algebraMap K L` it is
`fieldMonodromyBaseChange` of the module `FieldMonodromyBaseChange`.

For a field automorphism `φ` of `K` and an extension `ρ` of `φ` to `Ω`, the monodromy of the
pullback of `G` along `Spec φ` is the monodromy of `G` transported along conjugation by `ρ`
(`fieldMonodromyAutPullbackEquiv`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

-- Use the instances with which the lisse stalk functor was defined.
attribute [-instance] ModuleCat.instIsRightAdjointForgetLinearMapIdCarrier
  ModuleCat.isGrothendieckAbelian_of_commRing
  CategoryTheory.hasGlobalSectionsFunctor_of_hasLimitsOfShape

namespace Langlands.Henniart.Laumon

open ProEtale Scheme.FiniteEtale

section Restriction

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

/-- Restriction over `Y` along `h` followed by `Γ(S₁, (y₁ ≫ f)^* F) ≅ Γ(S₁, y₁^* f^* F)` is
`Γ(S₂, (y₂ ≫ f)^* F) ≅ Γ(S₂, y₂^* f^* F)` followed by restriction over `X` along `h`. -/
private theorem pullback_resOver_app_comp_map_upperStarComp {X Y S₁ S₂ : Scheme.{u}}
    (f : X ⟶ Y) {y₁ : S₁ ⟶ X} {y₂ : S₂ ⟶ X} (h : S₁ ⟶ S₂) (e : h ≫ y₂ = y₁)
    (e' : h ≫ y₂ ≫ f = y₁ ≫ f) (F : Sheaf (Scheme.ProEt.topology Y) A) :
    (resOver A h e').app F ≫ (Sheaf.Γ _ A).map ((upperStarComp A y₁ f).hom.app F) =
      (Sheaf.Γ _ A).map ((upperStarComp A y₂ f).hom.app F) ≫
        (resOver A h e).app ((f)^*[A].obj F) := by
  have hn := (globalSectionsToUpperStar A h).naturality ((upperStarComp A y₂ f).hom.app F)
  simp only [Functor.comp_map] at hn
  rw [resOver_app, resOver_app, Category.assoc, reassoc_of% hn, ← Functor.map_comp,
    ← Functor.map_comp]
  congr 2
  have key := upperStarFactor_hom_app_assoc A (rfl : y₂ ≫ f = y₂ ≫ f) e' e
    (rfl : y₁ ≫ f = y₁ ≫ f) F
  rw [upperStarFactor_rfl, upperStarFactor_rfl] at key
  rw [← cancel_epi ((upperStarFactor A e').hom.app F), Iso.hom_inv_id_app_assoc,
    reassoc_of% key, Iso.hom_inv_id_app, Category.comp_id]

/-- A commuting square of maps over the base gives a commuting square on sections after
pullback. -/
private theorem pullback_resOver_baseChange {X Y S T : Scheme.{u}} (f : X ⟶ Y)
    (s : S ⟶ Y) (t : T ⟶ X) (i : T ⟶ S) (hi : i ≫ s = t ≫ f)
    (a : S ⟶ S) (b : T ⟶ T) (ha : a ≫ s = s) (hb : b ≫ t = t)
    (h : i ≫ a = b ≫ i) (F : Sheaf (Scheme.ProEt.topology Y) A) :
    (resOver A a ha).app F ≫
      ((resOver A i hi).app F ≫ (Sheaf.Γ _ A).map ((upperStarComp A t f).hom.app F)) =
    ((resOver A i hi).app F ≫ (Sheaf.Γ _ A).map ((upperStarComp A t f).hom.app F)) ≫
      (resOver A b hb).app ((f)^*[A].obj F) := by
  have hbt : b ≫ t ≫ f = t ≫ f := by rw [← Category.assoc, hb]
  have hia : (i ≫ a) ≫ s = t ≫ f := by rw [Category.assoc, ha, hi]
  have hbi : (b ≫ i) ≫ s = t ≫ f := by rw [Category.assoc, hi, hbt]
  rw [← Category.assoc, resOver_comp A i a hi ha hia F, Category.assoc,
    ← pullback_resOver_app_comp_map_upperStarComp A f b hb hbt F, ← Category.assoc,
    resOver_comp A b i hbt hi hbi F, resOver_congr A h hia hbi]

end Restriction

section Stalk

open Scheme

variable {Y : Scheme.{u}} [IsLocallyNoetherian Y] [CompactSpace Y] [IsRegular Y] [ConnectedSpace Y]
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] {l : ℕ} [Fact l.Prime]
  {y : Spec (.of (AlgebraicClosure Ω)) ⟶ Y} {z : Spec (.of (AlgebraicClosure Ω')) ⟶ Y}
  (a : Spec (.of (AlgebraicClosure Ω')) ⟶ Spec (.of (AlgebraicClosure Ω)))
  (ha : a ≫ y = z) (G : LisseSheaf l Y)

local notation "U" => Scheme.universalCovers Y Ω

/-- Restriction of sections of a lisse sheaf along a map of geometric points over `Y` is an
isomorphism of stalks. -/
private theorem pullback_isIso_resOver_stalk :
    IsIso ((resOver (WeilCoefficients.{u} l) a ha).app G.obj.X) := by
  have := (U).isIso_ptRes_app
    (fun t H ↦ IsAdicLisseSheaf.exists_iso_upperStar_universalCover U t H.property) y G
  have hξ : (a ≫ (U).pt y) ≫ (U).proj y = z := by rw [Category.assoc, (U).pt_proj, ha]
  have hcomp : ((U).ptRes l y).app G.obj.X ≫ (resOver (WeilCoefficients.{u} l) a ha).app G.obj.X =
      (liftRes l y (a ≫ (U).pt y) hξ).app G.obj.X :=
    resOver_comp (WeilCoefficients.{u} l) a ((U).pt y) ha ((U).pt_proj y) hξ G.obj.X
  have := isIso_liftRes_app (l := l) y (a ≫ (U).pt y) hξ G
  exact IsIso.of_isIso_fac_left hcomp

end Stalk

section Field

variable {K L Ω ΩL : Type u} [Field K] [Field L] [Field Ω] [Field ΩL]
  [Algebra K Ω] [Algebra L ΩL]

/-- The extension of `ι : Ω →+* ΩL` to the algebraic closures. -/
private def extendRingHom (ι : Ω →+* ΩL) : AlgebraicClosure Ω →+* AlgebraicClosure ΩL :=
  letI : Algebra Ω (AlgebraicClosure ΩL) :=
    ((algebraMap ΩL (AlgebraicClosure ΩL)).comp ι).toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure Ω →ₐ[Ω] AlgebraicClosure ΩL).toRingHom

private theorem extendRingHom_algebraMap (ι : Ω →+* ΩL) (x : Ω) :
    extendRingHom ι (algebraMap Ω (AlgebraicClosure Ω) x) =
      algebraMap ΩL (AlgebraicClosure ΩL) (ι x) := by
  let : Algebra Ω (AlgebraicClosure ΩL) :=
    ((algebraMap ΩL (AlgebraicClosure ΩL)).comp ι).toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure Ω →ₐ[Ω] AlgebraicClosure ΩL).commutes x

private theorem pullback_fieldGaloisLift_algebraMap {F E : Type u} [Field F] [Field E]
    [Algebra F E] [IsSepClosure F E] (σ : Gal(E/F)) (x : E) :
    fieldGaloisLift F E σ (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (σ x) := by
  have h : (fieldGaloisLift F E σ).restrictNormal E = σ :=
    (fieldGaloisLift F E).symm_apply_apply σ
  rw [← AlgEquiv.restrictNormal_commutes, h]

private theorem extendRingHom_commutes [IsSepClosure K Ω] [IsSepClosure L ΩL] (ι : Ω →+* ΩL)
    (σ : Gal(Ω/K)) (τ : Gal(ΩL/L)) (h : ∀ x, ι (σ x) = τ (ι x)) :
    (extendRingHom ι).comp (fieldGaloisLift K Ω σ).toRingEquiv.toRingHom =
      (fieldGaloisLift L ΩL τ).toRingEquiv.toRingHom.comp (extendRingHom ι) := by
  have := IsSepClosure.sep_closed K (K := Ω)
  have : IsPurelyInseparable Ω (AlgebraicClosure Ω) :=
    Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed
  apply IsPurelyInseparable.injective_comp_algebraMap Ω (AlgebraicClosure Ω) (AlgebraicClosure ΩL)
  ext x
  change extendRingHom ι (fieldGaloisLift K Ω σ (algebraMap Ω (AlgebraicClosure Ω) x)) =
    fieldGaloisLift L ΩL τ (extendRingHom ι (algebraMap Ω (AlgebraicClosure Ω) x))
  rw [pullback_fieldGaloisLift_algebraMap, extendRingHom_algebraMap, extendRingHom_algebraMap,
    pullback_fieldGaloisLift_algebraMap, h]

/-- `Spec` of the extension of `ι` to the algebraic closures. -/
private abbrev specExtend (ι : Ω →+* ΩL) :
    Spec (.of (AlgebraicClosure ΩL)) ⟶ Spec (.of (AlgebraicClosure Ω)) :=
  Spec.map (CommRingCat.ofHom (extendRingHom ι))

variable (φ : K →+* L) (ι : Ω →+* ΩL) (hι : ∀ x, ι (algebraMap K Ω x) = algebraMap L ΩL (φ x))

include hι in
private theorem specExtend_point :
    specExtend ι ≫ fieldGeometricPoint K Ω =
      fieldGeometricPoint L ΩL ≫ Spec.map (CommRingCat.ofHom φ) := by
  simp only [fieldGeometricPoint, pointOfAlgebra, Category.comp_id, ← Spec.map_comp]
  congr 1
  ext x
  change extendRingHom ι (algebraMap K (AlgebraicClosure Ω) x) =
    algebraMap L (AlgebraicClosure ΩL) (φ x)
  rw [IsScalarTower.algebraMap_apply K Ω (AlgebraicClosure Ω), extendRingHom_algebraMap, hι,
    IsScalarTower.algebraMap_apply L ΩL (AlgebraicClosure ΩL)]

variable {l : ℕ} [Fact l.Prime]

local notation "s_K" => fieldGeometricPoint K Ω
local notation "s_L" => fieldGeometricPoint L ΩL
local notation "f" => Spec.map (CommRingCat.ofHom φ)

/-- The stalk comparison as an isomorphism of `ℚ̄_ℓ`-modules: restriction along `Spec ι̃`
followed by `Γ((s_L ≫ f)^* G) ≅ Γ(s_L^* f^* G)`. -/
private def fieldStalkPullbackIso (G : LisseSheaf l (Spec (.of K))) :
    (lisseStalk l s_K).obj G ≅ (lisseStalk l s_L).obj (G.upperStar l f) := by
  let r := (resOver (WeilCoefficients.{u} l) (specExtend ι)
    (specExtend_point φ ι hι)).app G.obj.X
  let hr : IsIso r := pullback_isIso_resOver_stalk (specExtend ι) (specExtend_point φ ι hι) G
  exact @asIso (WeilCoefficients.{u} l) _ _ _ r hr ≪≫ upperStarStalkIso l f s_L G.obj.X

/-- **Stalks of a pullback along a map of fields.** The stalk of `G` at `Spec Ω̄ → Spec K`
identifies with the stalk of its pullback along `Spec φ` at `Spec Ω̄_L → Spec L`, through the
extension `ι` of `φ` to the separable closures. -/
def fieldMonodromyPullback (G : LisseSheaf l (Spec (.of K))) :
    LisseMonodromy.StalkSpace s_K G ≃ₗ[PadicAlgCl l]
      LisseMonodromy.StalkSpace s_L (G.upperStar l f) :=
  WeilCoefficients.linearEquivOfIso (fieldStalkPullbackIso φ ι hι G)

private theorem fieldStalkPullbackIso_commutes [IsSepClosure K Ω] [IsSepClosure L ΩL]
    (G : LisseSheaf l (Spec (.of K))) (σ : Gal(Ω/K)) (τ : Gal(ΩL/L))
    (h : ∀ x, ι (σ x) = τ (ι x)) :
    ((universalLisseMonodromy l (Spec (.of K)) Ω).mono
      (fieldGaloisToAut K Ω σ).asIso).hom.app G ≫ (fieldStalkPullbackIso φ ι hι G).hom =
      (fieldStalkPullbackIso φ ι hι G).hom ≫ ((universalLisseMonodromy l (Spec (.of L)) ΩL).mono
        (fieldGaloisToAut L ΩL τ).asIso).hom.app (G.upperStar l f) := by
  let a := (specMapIso (fieldGaloisLift K Ω σ).toRingEquiv).hom
  let b := (specMapIso (fieldGaloisLift L ΩL τ).toRingEquiv).hom
  have ha : a ≫ s_K = s_K :=
    specMapIso_hom_comp_pointOfAlgebra (𝟙 (Spec (.of K))) (fieldGaloisLift K Ω σ)
  have hb : b ≫ s_L = s_L :=
    specMapIso_hom_comp_pointOfAlgebra (𝟙 (Spec (.of L))) (fieldGaloisLift L ΩL τ)
  have hab : specExtend ι ≫ a = b ≫ specExtend ι := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (Spec.map ∘ CommRingCat.ofHom) (extendRingHom_commutes ι σ τ h)
  have hK : ((universalLisseMonodromy l (Spec (.of K)) Ω).mono
      (fieldGaloisToAut K Ω σ).asIso).hom.app G =
      (resOver (WeilCoefficients.{u} l) a ha).app G.obj.X :=
    LisseMonodromy.mono_galoisToAut_hom_app (universalLisseMonodromy l (Spec (.of K)) Ω)
      (𝟙 (Spec (.of K))) (fieldGaloisLift K Ω σ) G
  have hL : ((universalLisseMonodromy l (Spec (.of L)) ΩL).mono
      (fieldGaloisToAut L ΩL τ).asIso).hom.app (G.upperStar l f) =
      (resOver (WeilCoefficients.{u} l) b hb).app ((f)^*[WeilCoefficients.{u} l].obj G.obj.X) :=
    LisseMonodromy.mono_galoisToAut_hom_app (universalLisseMonodromy l (Spec (.of L)) ΩL)
      (𝟙 (Spec (.of L))) (fieldGaloisLift L ΩL τ) (G.upperStar l f)
  rw [hK, hL]
  exact pullback_resOver_baseChange (WeilCoefficients.{u} l) f s_K s_L (specExtend ι)
    (specExtend_point φ ι hι) a b ha hb hab G.obj.X

/-- The stalk comparison intertwines the actions of automorphisms `σ` of `Ω` over `K` and `τ` of
`ΩL` over `L` with `ι ∘ σ = τ ∘ ι`. -/
theorem fieldMonodromyPullback_commutes [IsSepClosure K Ω] [IsSepClosure L ΩL]
    (G : LisseSheaf l (Spec (.of K))) (σ : Gal(Ω/K)) (τ : Gal(ΩL/L))
    (h : ∀ x, ι (σ x) = τ (ι x)) (v : LisseMonodromy.StalkSpace s_K G) :
    fieldMonodromyPullback φ ι hι G (fieldMonodromy l K Ω G σ v) =
      fieldMonodromy l L ΩL (G.upperStar l f) τ (fieldMonodromyPullback φ ι hι G v) := by
  have e := congrArg ((WeilCoefficients.toModuleCat l).map)
    (fieldStalkPullbackIso_commutes φ ι hι G σ τ h)
  simp only [Functor.map_comp] at e
  exact congrArg (fun m ↦ ModuleCat.Hom.hom m v) e

private theorem fieldStalkPullbackIso_naturality {G H : LisseSheaf l (Spec (.of K))}
    (a : G ⟶ H) :
    (lisseStalk l s_K).map a ≫ (fieldStalkPullbackIso φ ι hι H).hom =
      (fieldStalkPullbackIso φ ι hι G).hom ≫
        (lisseStalk l s_L).map (ObjectProperty.homMk ((f)^*ᵃ[l].map a.hom) :
          G.upperStar l f ⟶ H.upperStar l f) := by
  have h₁ : (stalkFunctor l s_K).map a.hom.hom ≫ (resOver (WeilCoefficients.{u} l)
        (specExtend ι) (specExtend_point φ ι hι)).app H.obj.X =
      (resOver (WeilCoefficients.{u} l) (specExtend ι)
        (specExtend_point φ ι hι)).app G.obj.X ≫
        (stalkFunctor l (s_L ≫ f)).map a.hom.hom :=
    (resOver (WeilCoefficients.{u} l) (specExtend ι)
      (specExtend_point φ ι hι)).naturality a.hom.hom
  have h₂ := upperStarStalkIso_hom_naturality l f s_L a.hom.hom
  have key : (stalkFunctor l s_K).map a.hom.hom ≫
      ((resOver (WeilCoefficients.{u} l) (specExtend ι)
        (specExtend_point φ ι hι)).app H.obj.X ≫ (upperStarStalkIso l f s_L H.obj.X).hom) =
    ((resOver (WeilCoefficients.{u} l) (specExtend ι)
        (specExtend_point φ ι hι)).app G.obj.X ≫ (upperStarStalkIso l f s_L G.obj.X).hom) ≫
      (stalkFunctor l s_L).map ((f)^*[WeilCoefficients.{u} l].map a.hom.hom) := by
    rw [← Category.assoc, h₁, Category.assoc, h₂]
    exact (Category.assoc _ _ _).symm
  exact key

/-- The stalk comparison is natural in the lisse sheaf. -/
theorem fieldMonodromyPullback_naturality {G H : LisseSheaf l (Spec (.of K))} (a : G ⟶ H)
    (v : LisseMonodromy.StalkSpace s_K G) :
    fieldMonodromyPullback φ ι hι H (lisseStalkMap l K Ω a v) =
      lisseStalkMap l L ΩL (ObjectProperty.homMk ((f)^*ᵃ[l].map a.hom) :
          G.upperStar l f ⟶ H.upperStar l f) (fieldMonodromyPullback φ ι hι G v) := by
  have e := congrArg (fun m ↦ ((WeilCoefficients.toModuleCat l).map m).hom v)
    (fieldStalkPullbackIso_naturality φ ι hι a)
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at e
  exact e

end Field

section Automorphism

open Langlands.Ramification.Local

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (φ : K ≃+* K) (ρ : Ω ≃+* Ω) (hρ : ∀ x, ρ (algebraMap K Ω x) = algebraMap K Ω (φ x))
  {l : ℕ} [Fact l.Prime]

/-- **Monodromy of the pullback along a field automorphism.** For an automorphism `φ` of `K` and
an extension `ρ` of `φ` to the separable closure `Ω`, the monodromy of the pullback of `G` along
`Spec φ` is the monodromy of `G` restricted along conjugation `σ ↦ ρ⁻¹ ∘ σ ∘ ρ`, the inverse of
`semilinearAutCongr φ ρ hρ`. The underlying linear map is `fieldMonodromyPullback`. -/
def fieldMonodromyAutPullbackEquiv (G : LisseSheaf l (Spec (.of K))) :
    FiniteRepresentation.Equiv
      ((fieldMonodromyRepresentation l K Ω G).restrict
        (semilinearAutCongr φ ρ hρ).symm.toMonoidHom)
      (fieldMonodromyRepresentation l K Ω
        (G.upperStar l (Spec.map (CommRingCat.ofHom φ.toRingHom)))) :=
  Representation.Equiv.mk (fieldMonodromyPullback φ.toRingHom ρ.toRingHom hρ G) fun h =>
    LinearMap.ext fun v => by
      change fieldMonodromyPullback φ.toRingHom ρ.toRingHom hρ G
          (fieldMonodromy l K Ω G ((semilinearAutCongr φ ρ hρ).symm h) v) =
        fieldMonodromy l K Ω _ h (fieldMonodromyPullback φ.toRingHom ρ.toRingHom hρ G v)
      refine fieldMonodromyPullback_commutes φ.toRingHom ρ.toRingHom hρ G _ h (fun x => ?_) v
      change ρ ((semilinearAutCongr φ ρ hρ).symm h x) = h (ρ x)
      calc ρ ((semilinearAutCongr φ ρ hρ).symm h x)
          = semilinearAutCongr φ ρ hρ ((semilinearAutCongr φ ρ hρ).symm h) (ρ x) := by
            rw [semilinearAutCongr_apply, RingEquiv.symm_apply_apply]
        _ = h (ρ x) := by rw [MulEquiv.apply_symm_apply]

theorem fieldMonodromyAutPullbackEquiv_apply (G : LisseSheaf l (Spec (.of K)))
    (v : LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G) :
    fieldMonodromyAutPullbackEquiv φ ρ hρ G v =
      fieldMonodromyPullback φ.toRingHom ρ.toRingHom hρ G v :=
  rfl

end Automorphism

end Langlands.Henniart.Laumon
