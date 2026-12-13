import Langlands.AbelianScheme.Tate.InertiaFixedFieldToricSpecialization
import Langlands.AbelianScheme.Tate.IdentityComponentModelAction

/-! # The residue field model of the strict special identity component -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.Tate.PrimeAdic
open Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open scoped CategoryTheory.MonObj Padic

namespace Langlands.AbelianScheme.NeronBaseChange

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "V" => 𝒪[K]
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "F" => ResidueField V
local notation "k" => AlgebraicClosure (ResidueField W)
local notation "a" => Spec.algebraMap V F
local notation "b" => Spec.algebraMap F k
local notation "c" => geometricSpecialPoint W
local notation "d" => Spec.algebraMap V W
local notation "δ" => geometricSpecialPoint V
local notation "θ" => Iso.hom (inertiaFixedFieldGeometricResidueSpecIso K Ω)
local notation "Nₑ[" N "]" => NeronModel.inertiaFixedFieldBaseChange K Ω N

private local instance : IsDiscreteValuationRing W := (inertiaFixedFieldStrictTrait K Ω).1
private local instance : IsScalarTower V W (absoluteInertiaFixedField K Ω) :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem strictResidueSquare : b ≫ a = c ≫ d := by
  simp only [geometricSpecialPoint, Spec.algebraMap, ← Spec.map_comp]
  congr 1

variable {A : AbelianScheme (Spec (.of K))}

local notation "v[" N "," i "]" => MonoidHom.comp (MulEquiv.toMonoidHom (inertiaFixedFieldSpecialPointsEquiv K Ω N))
  (postcompPoints (Over.mk (𝟙 _)) (CommGroupScheme.groupHom i))

open private baseChangeSectionPointsEquiv baseChangeSectionPointsEquiv_left
  from Langlands.AbelianScheme.InertiaFixedFieldNeronPointComparison

private theorem specialPoints_left (N : NeronModel V K A)
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (x : Over.mk (𝟙 _) ⟶ J.toGrp.X) :
    ((v[N,i]) x).left = θ ≫ x.left ≫ (CommGroupScheme.groupHom i).hom.hom.left ≫
      pullback.fst (pullback.snd N.group.toGrp.X.hom d) c ≫ pullback.fst N.group.toGrp.X.hom d := by
  change θ ≫ (baseChangeSectionPointsEquiv c (Nₑ[N]).group.toGrp
    (x ≫ (CommGroupScheme.groupHom i).hom.hom)).left ≫ pullback.fst N.group.toGrp.X.hom d = _
  erw [baseChangeSectionPointsEquiv_left, Over.comp_left, Category.assoc, Category.assoc]

private theorem componentTate_apply (N : NeronModel V K A) (ℓ : ℕ) [Fact ℓ.Prime]
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i))
    (x : Rational J.toGrp (Over.mk (𝟙 _)) ℓ) :
    inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi x = rationalPointMap ℓ (v[N,i]) x := by
  rw [rationalPointMap_comp]
  rfl

/-- The strict geometric special identity component has a smooth quasi-compact separated
residue field model. Its model action is the action on the original geometric special
points whenever the test endomorphisms correspond via the residue projection. -/
def HasInertiaFixedFieldComponentModel (N : NeronModel V K A)
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i)) : Prop :=
  ∃ (H : Grp (Over (Spec (.of F)))) (j : J.toGrp ≅ (Over.pullback b).mapGrp.obj H),
    Smooth H.X.hom ∧ QuasiCompact H.X.hom ∧ IsSeparated H.X.hom ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Over.mk δ ⟶ Over.mk δ) (τ : Over.mk b ⟶ Over.mk b),
      σ.left ≫ θ = θ ≫ τ.left → ∀ x,
      inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi (modelTateAction j ℓ τ x) =
        rationalPointMap ℓ (precompPoints σ N.group.toGrp)
          (inertiaFixedFieldComponentTateEquiv K Ω ℓ N i hi x)

theorem hasInertiaFixedFieldComponentModel (N : NeronModel V K A)
    {J : CommGroupScheme (Spec (.of k))} (i : J ⟶ (Nₑ[N]).geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent (Nₑ[N]).geometricSpecialFibre.toGrp (CommGroupScheme.groupHom i)) :
    HasInertiaFixedFieldComponentModel K Ω N i hi := by
  let G := N.group.toGrp
  let G₀ := (Over.pullback a).mapGrp.obj G
  have : Smooth G.X.hom := N.property.smooth
  have : IsSeparated G.X.hom := N.property.separated
  have : Smooth G₀.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom a))
  have : IsSeparated G₀.X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom a))
  let e := modelSquareIso a b c d G (strictResidueSquare K Ω)
  obtain ⟨H, m, j, _, hs, hq, ht, hj⟩ := hasIdentityComponentModel e (CommGroupScheme.groupHom i) hi
  refine ⟨H, j, hs, hq, ht, ?_⟩
  intro ℓ hℓ σ τ hστ x
  let p := m.hom.hom.left ≫ pullback.fst G.X.hom a
  have hp : modelProjection j ≫ p = (CommGroupScheme.groupHom i).hom.hom.left ≫
      pullback.fst (pullback.snd G.X.hom d) c ≫ pullback.fst G.X.hom d :=
    (Category.assoc (modelProjection j) m.hom.hom.left (pullback.fst G.X.hom a)).symm.trans
      ((congrArg (fun z => z ≫ pullback.fst G.X.hom a) hj).trans
        ((Category.assoc _ (modelProjection e) _).trans (congrArg
          (fun z => (CommGroupScheme.groupHom i).hom.hom.left ≫ z)
          (modelProjection_square a b c d G (strictResidueSquare K Ω)))))
  have hv : ∀ y, ((v[N,i]) y).left = θ ≫ y.left ≫ modelProjection j ≫ p := by
    intro y
    rw [hp]
    exact specialPoints_left K Ω N i y
  rw [componentTate_apply, componentTate_apply]
  exact LinearMap.congr_fun (modelTateAction_compare j (v[N,i]) θ p hv ℓ σ τ hστ) x

end Langlands.AbelianScheme.NeronBaseChange
