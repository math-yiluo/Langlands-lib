import Langlands.Geometry.Building.SplitTowerRestriction
import Langlands.Geometry.Building.SplitApartmentGaloisFixedPoint

/-! # Scalar extension of split apartments in a field tower -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building.KPApartmentData

variable {k F E : Type u} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {j : T.toGrp ⟶ G}

local notation "b" => algebraBaseMap k F
local notation "c" => algebraBaseMap F E
local notation "d" => algebraBaseMap k E
local notation "T_F" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "T_E" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange d) T
local notation "G_F" => baseChanged k F G
local notation "G_E" => baseChanged k E G
local notation "j_F" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange b) j : CommGroupScheme.toGrp T_F ⟶ G_F)
local notation "j_E" =>
  (CategoryTheory.Functor.map (GroupScheme.baseChange d) j : CommGroupScheme.toGrp T_E ⟶ G_E)
local notation "e" => torusTowerIso k F E T
local notation "p" => towerBaseChangeIso k F E G
local notation "hsq" => towerBaseChangeIso_square k F E j

private instance affineIntermediate : IsAffineHom (G_F).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance affineDirect : IsAffineHom (G_E).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom d)
  infer_instance

private instance smoothIntermediate : Smooth (G_F).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom b)
  infer_instance

local notation "Restrict" => @RootFunctionFamily.towerFieldRestrict k F E _ _ _ _ _ _ _ T G

set_option maxHeartbeats 450000 in
/-- Scalar extension from a split intermediate apartment to the direct upper
apartment. Its directions are base change followed by the inverse torus tower
isomorphism. Its restricted values and its action on building representatives
agree with the split scalar extension in the iterated base change. -/
theorem exists_splitTower_scalarExtension
    [hmF : Mono (j_F).hom.hom.left] [hmE : Mono (j_E).hom.hom.left]
    (hGF : IsConnectedReductive G_F) (hT : IsSplitTorus (T_F).toGrp)
    (hmax : IsMaximalTorus (T := T_F) j_F)
    {v : Valuation F (WithZero (Multiplicative ℤ))}
    {w : Valuation E (WithZero (Multiplicative ℤ))}
    {r : ℝ} (hr : 0 < r)
    (horder : ∀ t : Fˣ,
      IntegerValuation.order w (Units.map (algebraMap F E).toMonoidHom t) =
        r * IntegerValuation.order v t)
    (hnontrivial : ∃ t : Fˣ, IntegerValuation.order v t ≠ 0)
    (D : @KPApartmentData F _ T_F G_F j_F hmF affineIntermediate (IntegerValuation.order v))
    (A : @KPApartmentData E _ T_E G_E j_E hmE affineDirect (IntegerValuation.order w)) :
    ∃ (α : D.Apartment → A.Apartment) (f : D.ReducedBuilding → A.ReducedBuilding),
      (∀ x, Restrict (α x).val = (x.val).rescale r) ∧
      (∀ x, f (D.apartmentMap x) = A.apartmentMap (α x)) ∧
      (∀ g x, f (g • x) = fieldEmbeddingSectionHom k F E G g • f x) ∧
      (∀ (x : D.Apartment) (z : V T_F),
        α ((rootAnnihilator j_F).mkQ z +ᵥ x) =
          (rootAnnihilator j_E).mkQ ((cocharacterRealCongr e).symm
            ((splitCocharacterBaseChange (K := E) T_F hT) (r • z))) +ᵥ α x) ∧
      Function.Injective (fun y : A.Apartment => Restrict y.val) :=
  @exists_splitMaximalTorus_scalarExtension_transport F E _ _ _ T_F G_F affineIntermediate
    smoothIntermediate j_F hmF v w T_E G_E affineDirect j_E hmE e p hsq hGF hT hmax r hr
    horder hnontrivial D A (fieldEmbeddingSectionHom k F E G)
    (rationalPoints_map_towerBaseChangeIso_rationalExtend k F E G)
    Restrict (RootFunctionFamily.towerFieldRestrict_eq (F := F) (T := T) (G := G))

set_option maxHeartbeats 450000 in
omit [Smooth G.X.hom] in
/-- Injective restriction reflects fixedness under a specified compatible pair
of coefficient automorphisms. -/
theorem galoisFixed_of_splitTowerRestrict_aut [hm : Mono (j_E).hom.hom.left]
    {ω : Eˣ → ℝ} (A : @KPApartmentData E _ T_E G_E j_E hm affineDirect ω)
    (hA : @GaloisStable k E _ _ _ T G _ j hm ω A)
    (hinj : Function.Injective (fun x : A.Apartment => Restrict x.val))
    (x : A.Apartment) {φ : RootFunctionFamily T_F G_F}
    (r : ℝ) (hx : Restrict x.val = φ.rescale r) (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[k] E)
    (hc' : ∀ z : F, τ (algebraMap F E z) = algebraMap F E (σ z))
    (hφ : RootFunctionFamily.galoisAction k F T G σ φ = φ) :
    RootFunctionFamily.galoisAction k E T G τ x.val = x.val := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let y := A.galoisAction k E j hA τ x
  have hy : y = x := by
    apply hinj
    change Restrict (RootFunctionFamily.galoisAction k E T G τ x.val) = Restrict x.val
    rw [RootFunctionFamily.towerFieldRestrict_galoisAction σ τ hc', hx]
    have he : RootFunctionFamily.galoisAction k F T G σ (φ.rescale r) =
        (RootFunctionFamily.galoisAction k F T G σ φ).rescale r := by
      apply RootFunctionFamily.ext
      intro a g
      rfl
    rw [he, hφ]
  exact congrArg KPApartmentData.Apartment.val hy

set_option maxHeartbeats 300000 in
omit [Smooth G.X.hom] in
/-- A point of a Galois-stable upper apartment is fixed if restriction is
injective there and its restriction is a scaled fixed intermediate family. -/
theorem galoisFixed_of_splitTowerRestrict [Normal k F] [hm : Mono (j_E).hom.hom.left]
    {ω : Eˣ → ℝ} (A : @KPApartmentData E _ T_E G_E j_E hm affineDirect ω)
    (hA : @GaloisStable k E _ _ _ T G _ j hm ω A)
    (hinj : Function.Injective (fun x : A.Apartment => Restrict x.val))
    (x : A.Apartment) {φ : RootFunctionFamily T_F G_F}
    (hφ : ∀ σ : F ≃ₐ[k] F, RootFunctionFamily.galoisAction k F T G σ φ = φ)
    (r : ℝ) (hx : Restrict x.val = φ.rescale r) (τ : E ≃ₐ[k] E) :
    RootFunctionFamily.galoisAction k E T G τ x.val = x.val :=
  @galoisFixed_of_splitTowerRestrict_aut k F E _ _ _ _ _ _ _ T G _ j hm ω A hA hinj x φ
    r hx (τ.restrictNormal F) τ (fun z => (AlgEquiv.restrictNormal_commutes τ F z).symm)
    (hφ (τ.restrictNormal F))

end Langlands.Geometry.Building.KPApartmentData
