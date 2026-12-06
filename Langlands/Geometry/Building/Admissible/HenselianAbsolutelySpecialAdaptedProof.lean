import Langlands.Geometry.Building.Admissible.HenselianAbsolutelySpecialAdaptedStatement
import Langlands.Geometry.Building.Admissible.HenselianAdaptedProof
import Langlands.Geometry.Building.QuasiSplitScalarExtensionComparisonProof
import Langlands.GroupScheme.Rational.TorusCentralizerTorusComparison

/-! # Closest-point adaptedness from absolute specialness -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private instance baseChangedAffine {k ℓ : Type u} [Field k] [Field ℓ]
    [Algebra k ℓ] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k ℓ G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

section Normalization

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
  [FiniteDimensional (inertiaFixedField F) ℓ] [IsGalois (inertiaFixedField F) ℓ]

local notation "K" => inertiaFixedField F
local notation "v" => MaximalUnramified.valuation F

private theorem valuation_le_one_iff_norm
    (w : Valuation ℓ (WithZero (Multiplicative ℤ))) (hw : Function.Surjective w)
    {e : ℕ} (he : ∀ a : K, w (algebraMap K ℓ a) = v a ^ e) (a : ℓ) :
    w a ≤ 1 ↔ v (Algebra.norm K a) ≤ 1 := by
  classical
  have hσ (σ : ℓ ≃ₐ[K] ℓ) : w (σ a) = w a :=
    MaximalUnramified.valuation_invariant_of_pow F ℓ w hw he σ.toRingEquiv a
  have hnorm :
      w (algebraMap K ℓ (Algebra.norm K a)) = w a ^ Fintype.card (ℓ ≃ₐ[K] ℓ) := by
    rw [Algebra.norm_eq_prod_automorphisms, map_prod]
    simp only [hσ, Finset.prod_const, Finset.card_univ]
  let : Valuation.HasExtension v w := IntegerValuation.hasExtension_of_pow _ w he
  rw [← Valuation.HasExtension.val_map_le_one_iff v w (Algebra.norm K a), hnorm,
    pow_le_one_iff_of_nonneg zero_le Fintype.card_ne_zero]

private theorem normalizedExtension_eq
    (w₁ w₂ : Valuation ℓ (WithZero (Multiplicative ℤ)))
    (hw₁ : Function.Surjective w₁) (hw₂ : Function.Surjective w₂) {e₁ e₂ : ℕ}
    (he₁ : ∀ a : K, w₁ (algebraMap K ℓ a) = v a ^ e₁)
    (he₂ : ∀ a : K, w₂ (algebraMap K ℓ a) = v a ^ e₂) :
    w₁ = w₂ ∧ e₁ = e₂ := by
  have hequiv : w₁.IsEquiv w₂ := Valuation.isEquiv_iff_val_le_one.mpr fun {a} =>
    (valuation_le_one_iff_norm F ℓ w₁ hw₁ he₁ a).trans
      (valuation_le_one_iff_norm F ℓ w₂ hw₂ he₂ a).symm
  have hval := Langlands.Global.AdelicFunctoriality.valuation_eq_of_isEquiv_of_surjective
    hequiv hw₁ hw₂
  obtain ⟨a, ha⟩ := MaximalUnramified.valuation_surjective F (WithZero.exp (1 : ℤ))
  rw [hval] at he₁
  have hpow := (he₁ a).symm.trans (he₂ a)
  rw [ha, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at hpow
  have hexp := WithZero.exp_injective hpow
  simp only [nsmul_eq_mul, mul_one] at hexp
  exact ⟨hval, by exact_mod_cast hexp⟩

end Normalization

section TargetTorus

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} {B : IntegerValuationBuildingData v G}
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {t : T.toGrp ⟶ G} {s : B.S ⟶ T}

local notation "b" => algebraBaseMap k ℓ
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "tℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) t

private theorem exists_familyTargetTorusIso
    (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring) (hG : IsQuasiSplit G)
    (Z : TorusCentralizerTorusData B.i) (hs : CommGroupScheme.groupHom s ≫ t = B.i)
    (ht : IsMaximalTorus t) (hT : IsMaximalSplitTorus (T := Tℓ) tℓ) :
    let E := quasiSplitScalarExtensions hv hH Z hG
    ∃ eS : (E ℓ).target.S ≅ Tℓ, (E ℓ).target.i = CommGroupScheme.groupHom eS.hom ≫ tℓ := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  have hrep :
      (torusCentralizer (torusCentralizerFactor B.i Z.represents ≫ Z.inclusion)).IsRepresentedBy
        Z.inclusion := by
    rw [torusCentralizerFactor_comp]
    exact Z.represents
  let C := Classical.choice (nonempty_splitPartBuildingData (ℓ := ℓ) hv hH Z.inclusion hG
    B.isMaximalSplitTorus.isSplitSubtorus.1 (torusCentralizerFactor B.i Z.represents)
    Z.isClosedSubgroup hrep)
  change ∃ eS : C.building.S ≅ Tℓ, C.building.i = CommGroupScheme.groupHom eS.hom ≫ tℓ
  have htRep := ht.isRepresentedBy_torusCentralizer_of_isTorus (CommGroupScheme.groupHom s)
    hs Z.inclusion Z.represents Z.isClosedSubgroup Z.isTorus
  let ρ := CommGroupScheme.isoOfGroupIso (Z.represents.isoOfIsRepresentedBy htRep)
  let ρℓ := (CommGroupScheme.baseChange b).mapIso ρ
  have hρℓ : CommGroupScheme.groupHom ρℓ.hom ≫ tℓ =
      (GroupScheme.baseChange b).map Z.inclusion := by
    change (GroupScheme.baseChange b).map (Z.represents.isoOfIsRepresentedBy htRep).hom ≫ tℓ = _
    rw [← Functor.map_comp, Z.represents.isoOfIsRepresentedBy_hom_comp htRep]
  let i := C.splitPart ≫ CommGroupScheme.groupHom ρℓ.hom
  have hi : i ≫ tℓ = C.building.i := by
    rw [Category.assoc, hρℓ, C.comp_eq]
  let : IsIso i := C.building.isMaximalSplitTorus.2 _ _ hT.isSplitSubtorus i hi
  exact ⟨CommGroupScheme.isoOfGroupIso (asIso i), hi.symm⟩

variable [IsGalois k ℓ] (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (hG : IsQuasiSplit G)
  (Z : TorusCentralizerTorusData B.i)

local notation "E" => quasiSplitScalarExtensions hv hH Z hG

private theorem specialPoints_of_comparison
    (comparison : QuasiSplitScalarExtensionComparisonStatement.{u})
    (ht : IsMaximalTorus t) (hT : IsMaximalSplitTorus (T := Tℓ) tℓ) :
    haveI : Mono (tℓ).hom.hom.left := mono_of_isMaximalSplitTorus hT
    ∀ {w : Valuation ℓ (WithZero (Multiplicative ℤ))} {e : ℕ}
      (D : KPApartmentData (S := Tℓ) tℓ (IntegerValuation.order w))
      (C : CentralizerDatum (S := Tℓ) tℓ)
      (_ : IntegerValuation.IsOmegaCompatible w D C)
      (θ : B.ReducedBuilding → D.ReducedBuilding),
      IsGaloisScalarExtension ℓ w t B s D e θ →
      w = (E ℓ).valuation →
      e = (E ℓ).ramificationIndex →
      ∀ (x : B.ReducedBuilding), IsAbsolutelySpecial E x →
        B.IsSpecialPoint x ∧ D.IsSpecialBuildingPoint (θ x) := by
  intro w e D C hω θ hθ hw he x hx
  let : Mono (tℓ).hom.hom.left := mono_of_isMaximalSplitTorus hT
  unfold QuasiSplitScalarExtensionComparisonStatement at comparison
  have hComparison := @comparison k _ G _ v hv hH hG B Z
  dsimp only at hComparison
  unfold IsAbsolutelySpecial at hx
  constructor
  · have hxK := hx k
    with_reducible_and_instances
      exact (hComparison.1 x).mp hxK
  subst w e
  obtain ⟨eS, heS⟩ : ∃ eS : (E ℓ).target.S ≅ Tℓ,
      (E ℓ).target.i = CommGroupScheme.groupHom eS.hom ≫ tℓ := by
    with_reducible_and_instances
      exact exists_familyTargetTorusIso (ℓ := ℓ) (B := B) (t := t) (s := s)
        hv hH hG Z hθ.comp_eq ht hT
  have hSquare : (E ℓ).target.i ≫ (Iso.refl (baseChanged k ℓ G)).hom =
      CommGroupScheme.groupHom eS.hom ≫ tℓ :=
    (Category.comp_id (E ℓ).target.i).trans heS
  let Bup : IntegerValuationBuildingData (E ℓ).valuation (baseChanged k ℓ G) :=
    ⟨(E ℓ).target.isConnectedReductive, _, _, hT, D, C, hω⟩
  have hMap : θ = (E ℓ).target.buildingComparison Bup eS (Iso.refl (baseChanged k ℓ G)) hSquare ∘
      (E ℓ).embedding := by
    with_reducible_and_instances
      exact (hComparison.2 ℓ T t s hθ.comp_eq ht hT D C hω eS hSquare θ).mp hθ
  change Bup.IsSpecialPoint (θ x)
  rw [hMap, Function.comp_apply]
  have hxℓ := hx ℓ
  with_reducible_and_instances
    exact ((E ℓ).target.isSpecialPoint_buildingComparison_iff Bup eS
      (Iso.refl (baseChanged k ℓ G)) hSquare ((E ℓ).embedding x)).mpr hxℓ

end TargetTorus

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- An absolutely special source point gives a Galois-fixed closest point satisfying
the stabilizer condition in the target apartment. -/
theorem henselianAbsolutelySpecialAdapted :
    HenselianAbsolutelySpecialAdaptedStatement.{u} := by
  have comparison : QuasiSplitScalarExtensionComparisonStatement.{u} :=
    quasiSplitScalarExtensionComparison
  have adapted : HenselianAdaptedStatement.{u} := henselianAdapted
  unfold HenselianAdaptedStatement at adapted
  intro F fieldF valuativeRelF topologyF localFieldF G H affineG affineH f hf B B' A aG haG
    Z T t s ht T' t' s' ht' ℓ fieldℓ algebraℓ finiteℓ galoisℓ vℓ hvℓ e he hT hT' DG DH θG θH
    hθG hθH hGℓ CG hωG hHℓ CH hωH Bℓ B'ℓ metric complete isometric hNPC hDist x y₁ hx hStab
  let hv := MaximalUnramified.valuation_surjective F
  let hH := MaximalUnramified.valuationSubring_isHenselian F
  let hG := MaximalUnramified.isQuasiSplit F B.isConnectedReductive
  let E := quasiSplitScalarExtensions hv hH Z hG
  have hNorm : vℓ = (E ℓ).valuation ∧ e = (E ℓ).ramificationIndex :=
    normalizedExtension_eq F ℓ vℓ (E ℓ).valuation hvℓ
      (E ℓ).valuation_surjective he (E ℓ).valuation_base
  dsimp only [E] at hNorm
  have hSpecial := @specialPoints_of_comparison (inertiaFixedField F) ℓ _ fieldℓ algebraℓ finiteℓ
    _ G affineG (MaximalUnramified.valuation F) B T t s galoisℓ hv hH hG Z comparison ht hT
    vℓ e DG CG hωG θG hθG hNorm.1 hNorm.2 x hx
  with_reducible_and_instances
    refine @adapted F fieldF valuativeRelF topologyF localFieldF G H affineG affineH f hf B B' A
      aG haG T t s ht T' t' s' ht' ℓ fieldℓ algebraℓ finiteℓ galoisℓ vℓ hvℓ e he hT hT'
      DG DH θG θH hθG hθH hGℓ CG hωG hHℓ CH hωH metric complete isometric hNPC hDist x y₁
      ?_ ?_ ?_
  · exact hSpecial.1
  · exact hSpecial.2
  · dsimp only [Bℓ, B'ℓ] at hStab ⊢
    with_reducible_and_instances exact hStab

end Langlands.Geometry.Building
