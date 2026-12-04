import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransport
import Langlands.Geometry.Building.RootFunctionFieldRestriction
import Langlands.Geometry.Building.Admissible.ScalarExtension.Rescale
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Transport of apartment points after ramified scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

section RootFamily

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Pulling a root-function family back through a field extension commutes
with transport by a based isomorphism. -/
theorem RootFunctionFamily.fieldRestrict_transportEquiv
    (e : S ≅ T) (f : G ≅ H)
    (ψ : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj S)
      ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)) :
    RootFunctionFamily.fieldRestrict (k := k)
      (RootFunctionFamily.transportEquiv
        ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso e)
        ((GroupScheme.baseChange (algebraBaseMap k K)).mapIso f) ψ) =
        RootFunctionFamily.transportEquiv e f (RootFunctionFamily.fieldRestrict (k := k) ψ) := by
  refine RootFunctionFamily.ext fun a g => ?_
  simp only [RootFunctionFamily.fieldRestrict_apply, RootFunctionFamily.transportEquiv_apply]
  have ha :
      (characterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso e)).symm
          (characterLattice.baseChange (algebraBaseMap k K) T a) =
        characterLattice.baseChange (algebraBaseMap k K) S ((characterLattice.congr e).symm a) := by
    change (CommGroupScheme.baseChange (algebraBaseMap k K)).map e.hom ≫
        characterLattice.baseChange (algebraBaseMap k K) T a =
      characterLattice.baseChange (algebraBaseMap k K) S (e.hom ≫ a)
    rw [characterLattice.baseChange_precomp]
  rw [ha]
  exact congrArg (ψ _) (rationalExtend_map k K f.inv g).symm

end RootFamily

namespace IntegerValuationBuildingData

section Transport

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {v : Valuation k (WithZero (Multiplicative ℤ))} {w : Valuation K (WithZero (Multiplicative ℤ))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

/-- The point `x'` of the apartment of `B'` represents the image of the point `x` of the
apartment of `B` under the automorphism `f`: after composing `f` with an inner automorphism
`Int(g)` that carries the torus of `B` to the torus of `B'`, the building comparison sends
the class of `x` to `g` times the class of `x'`. This is the relation
`MaximalUnramified.BuildingData.AutomorphismMapsPoint` for building data over an arbitrary
field with an integer-valued valuation. -/
def AutomorphismMapsPoint (B B' : IntegerValuationBuildingData v H) (f : H ≅ H)
    (x : B.Apartment) (x' : B'.Apartment) : Prop :=
  ∃ (g : rationalPoints H) (e : B.S ≅ B'.S)
    (he : B.i ≫ (f ≪≫ H.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ B'.i),
    B.buildingComparison B' e (f ≪≫ H.innerIso g) he (B.apartmentMap x) =
      g • B'.apartmentMap x'

set_option synthInstance.maxHeartbeats 200000 in
private instance baseChangedAffine : IsAffineHom (baseChanged k K H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap k K))
  infer_instance

/-- Building data over `K` on the literal base change `S_K → H_K` of the torus inclusion of
`B`, with a supplied apartment class `A`, centralizer datum `C` and their compatibility. -/
abbrev baseChangeData (B : IntegerValuationBuildingData v H)
    (hH : IsConnectedReductive (baseChanged k K H))
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i))
    (A : haveI := mono_of_isMaximalSplitTorus hi
      KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
        (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i)
        (IntegerValuation.order w))
    (C : CentralizerDatum (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
      (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i))
    (hA : haveI := mono_of_isMaximalSplitTorus hi
      IntegerValuation.IsOmegaCompatible w A C) :
    IntegerValuationBuildingData w (baseChanged k K H) where
  isConnectedReductive := hH
  S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S
  i := (GroupScheme.baseChange (algebraBaseMap k K)).map B.i
  isMaximalSplitTorus := hi
  apartment := A
  centralizer := C
  isOmegaCompatible := hA

local notation "b" => algebraBaseMap k K

/-- The correspondence of apartment points under scalar extension carries the automorphism
relation to the building data on the base-changed tori. -/
theorem automorphismMapsPoint_baseChangeData
    (B B' : IntegerValuationBuildingData v H)
    (hH : IsConnectedReductive (baseChanged k K H))
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj B.S)
      ((GroupScheme.baseChange b).map B.i))
    (hi' : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj B'.S)
      ((GroupScheme.baseChange b).map B'.i))
    (A : haveI := mono_of_isMaximalSplitTorus hi
      KPApartmentData (S := (CommGroupScheme.baseChange b).obj B.S)
        (G := baseChanged k K H) ((GroupScheme.baseChange b).map B.i)
        (IntegerValuation.order w))
    (A' : haveI := mono_of_isMaximalSplitTorus hi'
      KPApartmentData (S := (CommGroupScheme.baseChange b).obj B'.S)
        (G := baseChanged k K H) ((GroupScheme.baseChange b).map B'.i)
        (IntegerValuation.order w))
    (C : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj B.S)
      (G := baseChanged k K H) ((GroupScheme.baseChange b).map B.i))
    (C' : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj B'.S)
      (G := baseChanged k K H) ((GroupScheme.baseChange b).map B'.i))
    (hA : haveI := mono_of_isMaximalSplitTorus hi
      IntegerValuation.IsOmegaCompatible w A C)
    (hA' : haveI := mono_of_isMaximalSplitTorus hi'
      IntegerValuation.IsOmegaCompatible w A' C')
    {c : ℝ}
    (E : B.Apartment → (baseChangeData B hH hi A C hA).Apartment)
    (E' : B'.Apartment → (baseChangeData B' hH hi' A' C' hA').Apartment)
    (Φ' : B'.ReducedBuilding → (baseChangeData B' hH hi' A' C' hA').ReducedBuilding)
    (hE : ∀ x, RootFunctionFamily.fieldRestrict (k := k) (E x).val = x.val.rescale c)
    (hE' : ∀ x, RootFunctionFamily.fieldRestrict (k := k) (E' x).val = x.val.rescale c)
    (hinj' : Function.Injective (fun y : (baseChangeData B' hH hi' A' C' hA').Apartment =>
      RootFunctionFamily.fieldRestrict (k := k) y.val))
    (hΦ' : ∀ z, Φ' (B'.apartmentMap z) = (baseChangeData B' hH hi' A' C' hA').apartmentMap (E' z))
    (hΦg : ∀ g z, Φ' (g • z) = rationalExtend k K H g • Φ' z)
    {θ : H ≅ H} {x : B.Apartment} {x' : B'.Apartment}
    (hx : B.AutomorphismMapsPoint B' θ x x') :
    (baseChangeData B hH hi A C hA).AutomorphismMapsPoint (baseChangeData B' hH hi' A' C' hA')
      ((GroupScheme.baseChange b).mapIso θ) (E x) (E' x') := by
  obtain ⟨g, e, he, hx⟩ := hx
  let θ₀ := θ ≪≫ H.innerIso g
  let g_K := rationalExtend k K H g
  let θ₁ := (GroupScheme.baseChange b).mapIso θ ≪≫ (baseChanged k K H).innerIso g_K
  let e_K := (CommGroupScheme.baseChange b).mapIso e
  have hθ : (GroupScheme.baseChange b).mapIso θ₀ = θ₁ := by
    apply Iso.ext
    change (GroupScheme.baseChange b).map (θ.hom ≫ (H.innerIso g).hom) =
      (GroupScheme.baseChange b).map θ.hom ≫ ((baseChanged k K H).innerIso g_K).hom
    rw [Functor.map_comp, baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint]
  have he_K : (baseChangeData B hH hi A C hA).i ≫ θ₁.hom =
      CommGroupScheme.groupHom e_K.hom ≫ (baseChangeData B' hH hi' A' C' hA').i := by
    rw [← hθ]
    change (GroupScheme.baseChange b).map B.i ≫ (GroupScheme.baseChange b).map θ₀.hom =
      (GroupScheme.baseChange b).map (CommGroupScheme.groupHom e.hom) ≫
        (GroupScheme.baseChange b).map B'.i
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  refine ⟨g_K, e_K, he_K, ?_⟩
  let y := B.apartmentComparison B' e θ₀ he x
  have hy : (baseChangeData B hH hi A C hA).apartmentComparison
      (baseChangeData B' hH hi' A' C' hA') e_K θ₁ he_K (E x) = E' y := by
    apply hinj'
    change RootFunctionFamily.fieldRestrict (k := k)
        (RootFunctionFamily.transportEquiv e_K θ₁ (E x).val) =
      RootFunctionFamily.fieldRestrict (k := k) (E' y).val
    rw [← hθ, RootFunctionFamily.fieldRestrict_transportEquiv, hE, hE']
    exact RootFunctionFamily.ext fun _ _ => rfl
  have hxy : B'.apartmentMap y = g • B'.apartmentMap x' := by
    rw [← B.buildingComparison_apartmentMap B' e θ₀ he x]
    exact hx
  rw [(baseChangeData B hH hi A C hA).buildingComparison_apartmentMap
    (baseChangeData B' hH hi' A' C' hA') e_K θ₁ he_K (E x), hy, ← hΦ' y, hxy, hΦg, hΦ']

end Transport

end IntegerValuationBuildingData

/-- Over the maximal unramified extension of a non-archimedean local field, the relation
`MaximalUnramified.BuildingData.AutomorphismMapsPoint` is the general relation
`IntegerValuationBuildingData.AutomorphismMapsPoint`. -/
theorem MaximalUnramified.BuildingData.automorphismMapsPoint_iff
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
    (B B' : MaximalUnramified.BuildingData F H) (f : H ≅ H) (x : B.Apartment)
    (x' : B'.Apartment) :
    B.AutomorphismMapsPoint B' f x x' ↔
      IntegerValuationBuildingData.AutomorphismMapsPoint B B' f x x' :=
  Iff.rfl

/-- **Transport of the automorphism relation through scalar extension with scaled order.**
Let `K/k` be a field extension, `v`, `w` integer-valued valuations of `k` and `K`, `H` an
affine group over `k` whose base change `H_K` is connected reductive, and `B`, `B'` building
data for `H` whose base-changed split tori are maximal split in `H_K`. Over `K` take building
data on these base-changed tori with apartment classes `A`, `A'` for `w`. Suppose given maps
`E`, `E'` of apartments and a real `c` such that the literal restriction of every upstairs
point is the `c`-rescaled lower point, literal restriction is injective on the second upstairs
apartment, and a map `Φ'` of reduced buildings extends `E'` and is equivariant for
`H(k) → H(K)`. Then whenever the automorphism `θ` of `H` maps `x` to `x'`, its base change
maps `E x` to `E' x'`. -/
def RamifiedAutomorphismPointTransportStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {v : Valuation k (WithZero (Multiplicative ℤ))}
    {w : Valuation K (WithZero (Multiplicative ℤ))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    (B B' : IntegerValuationBuildingData v H)
    (hH : IsConnectedReductive (baseChanged k K H))
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i))
    (hi' : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B'.S)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map B'.i))
    (A : haveI := mono_of_isMaximalSplitTorus hi
      KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
        (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i)
        (IntegerValuation.order w))
    (A' : haveI := mono_of_isMaximalSplitTorus hi'
      KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B'.S)
        (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B'.i)
        (IntegerValuation.order w))
    (C : CentralizerDatum (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B.S)
      (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B.i))
    (C' : CentralizerDatum (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj B'.S)
      (G := baseChanged k K H) ((GroupScheme.baseChange (algebraBaseMap k K)).map B'.i))
    (hA : haveI := mono_of_isMaximalSplitTorus hi
      IntegerValuation.IsOmegaCompatible w A C)
    (hA' : haveI := mono_of_isMaximalSplitTorus hi'
      IntegerValuation.IsOmegaCompatible w A' C')
    (c : ℝ)
    (E : B.Apartment → (IntegerValuationBuildingData.baseChangeData B hH hi A C hA).Apartment)
    (E' : B'.Apartment →
      (IntegerValuationBuildingData.baseChangeData B' hH hi' A' C' hA').Apartment)
    (Φ' : B'.ReducedBuilding →
      (IntegerValuationBuildingData.baseChangeData B' hH hi' A' C' hA').ReducedBuilding),
    (∀ x, RootFunctionFamily.fieldRestrict (k := k) (E x).val = x.val.rescale c) →
    (∀ x, RootFunctionFamily.fieldRestrict (k := k) (E' x).val = x.val.rescale c) →
    Function.Injective
      (fun y : (IntegerValuationBuildingData.baseChangeData B' hH hi' A' C' hA').Apartment =>
        RootFunctionFamily.fieldRestrict (k := k) y.val) →
    (∀ z, Φ' (B'.apartmentMap z) =
      (IntegerValuationBuildingData.baseChangeData B' hH hi' A' C' hA').apartmentMap (E' z)) →
    (∀ g z, Φ' (g • z) = rationalExtend k K H g • Φ' z) →
    ∀ (θ : H ≅ H) (x : B.Apartment) (x' : B'.Apartment),
      B.AutomorphismMapsPoint B' θ x x' →
      (IntegerValuationBuildingData.baseChangeData B hH hi A C hA).AutomorphismMapsPoint
        (IntegerValuationBuildingData.baseChangeData B' hH hi' A' C' hA')
        ((GroupScheme.baseChange (algebraBaseMap k K)).mapIso θ) (E x) (E' x')

theorem ramifiedAutomorphismPointTransport :
    RamifiedAutomorphismPointTransportStatement.{u} := by
  intro k K _ _ _ v w H _ B B' hH hi hi' A A' C C' hA hA' c E E' Φ' hE hE' hinj hΦ hΦg θ x x' hx
  exact IntegerValuationBuildingData.automorphismMapsPoint_baseChangeData B B' hH hi hi' A A'
    C C' hA hA' E E' Φ' hE hE' hinj hΦ hΦg hx

end Langlands.Geometry.Building
