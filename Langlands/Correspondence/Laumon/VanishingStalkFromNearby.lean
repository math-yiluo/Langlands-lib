import Langlands.Correspondence.Laumon.FourierFiniteCycles
import Langlands.Correspondence.Laumon.PointStalkGalois

/-!
# Nearby and vanishing stalks at a point of zero special restriction

The second map of the specialization triangle gives an equivariant isomorphism at a point
where the special restriction of the complex has zero stalk.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option quotPrecheck false
set_option maxHeartbeats 600000

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

local notation "DΛ[" L "," X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj L X))

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Point

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
  (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
  (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)

local notation "U" => L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
local notation "V" => L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧)
local notation "P" => L((x)^*⟦Λ⟧)

private theorem pointStalkTransport_naturality_aux {Y : Scheme.{u}}
    {C C' : DΛ[Λ,Y]} (τ' : Y ⟶ Y) {X' : Scheme.{u}} (p : Y ⟶ X')
    (hp : τ' ≫ p = p) (e : C ⟶ C')
    (a : L((τ')^*⟦Λ⟧).obj C ⟶ C) (a' : L((τ')^*⟦Λ⟧).obj C' ⟶ C')
    (w : a ≫ e = L((τ')^*⟦Λ⟧).map e ≫ a') :
    let A := derivedUpperStarLowerStarAdjunction Λ p
    let R := R((p)_*⟦Λ⟧)
    let c := (leftDerivedUpperStarCompOfEq Λ hp).hom
    A.homEquiv _ _ (c.app (R.obj C) ≫ L((τ')^*⟦Λ⟧).map (A.counit.app C) ≫ a) ≫ R.map e =
      R.map e ≫ A.homEquiv _ _ (c.app (R.obj C') ≫ L((τ')^*⟦Λ⟧).map (A.counit.app C') ≫ a') := by
  dsimp only
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
  congr 1
  let E := L((τ')^*⟦Λ⟧)
  let A := derivedUpperStarLowerStarAdjunction Λ p
  let R := R((p)_*⟦Λ⟧)
  let c := (leftDerivedUpperStarCompOfEq Λ hp).hom
  calc
    (c.app (R.obj C) ≫ E.map (A.counit.app C) ≫ a) ≫ e =
        c.app (R.obj C) ≫ E.map (A.counit.app C ≫ e) ≫ a' := by
      have w' : a ≫ e = E.map e ≫ a' := w
      simp only [Category.assoc, w', Functor.map_comp]
    _ = c.app (R.obj C) ≫ E.map ((R ⋙ L((p)^*⟦Λ⟧)).map e ≫ A.counit.app C') ≫ a' := by
      rw [A.counit.naturality]
      simp only [Functor.id_map]
    _ = L((p)^*⟦Λ⟧).map (R.map e) ≫ c.app (R.obj C') ≫ E.map (A.counit.app C') ≫ a' := by
      simp only [Functor.map_comp, Functor.comp_map, ← Category.assoc]
      rw [c.naturality]
      rfl

/-- A map of complexes on the strict special fibre intertwining the semilinear maps for `σ`
also intertwines their actions on the coefficient complex of the stalk at `x`. -/
theorem pointStalkAction_naturality
    {C C' : DΛ[Λ,strictChartSpecial ι f]}
    (act : ∀ (g : Gal(endGenericClosure k/endField k)) (hg : (strictRingGalois g).comp ι = ι),
      L((strictChartSpecialGalois f g hg)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (g : Gal(endGenericClosure k/endField k)) (hg : (strictRingGalois g).comp ι = ι),
      L((strictChartSpecialGalois f g hg)^*⟦Λ⟧).obj C' ⟶ C')
    (g : C ⟶ C') (w : act σ hσ ≫ g = (U).map g ≫ act' σ hσ) :
    pointStalkAction Λ f C act x σ hσ τ hx ≫ pointComplexMap Λ ((P).map g) =
      pointComplexMap Λ ((P).map g) ≫ pointStalkAction Λ f C' act' x σ hσ τ hx := by
  rw [pointStalkAction_eq_transport, pointStalkAction_eq_transport]
  let a := pointStalkSemilinearTransport Λ C act x σ hσ τ hx
  let a' := pointStalkSemilinearTransport Λ C' act' x σ hσ τ hx
  have hw : a ≫ (P).map g = (V).map ((P).map g) ≫ a' := by
    rw [show a = _ from pointStalkSemilinearTransport_eq Λ C act x σ hσ τ hx,
      show a' = _ from pointStalkSemilinearTransport_eq Λ C' act' x σ hσ τ hx]
    rw [Category.assoc, ← Functor.map_comp, w, Functor.map_comp,
      ← Category.assoc, ← Category.assoc]
    congr 1
    exact ((pullbackSquareComparison Λ (CommSq.mk hx)).hom.naturality g).symm
  dsimp only [pointComplexMap]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    (pointStalkTransport_naturality_aux Λ _ (toSpecZ (Spec (.of F))) (comp_toSpecZ _) _ a a' hw)

end Point

section Vanishing

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  (B : DΛ[Λ,X])
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))

local notation "ι₀" => endStrictRingHom k
local notation "x" => rationalStrictChartPoint x₀ hx₀
local notation "P" => L((x)^*⟦Λ⟧)
local notation "T" => chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)

/-- The arrow from the nearby to the vanishing stalk is invertible when the stalk of the
special restriction vanishes. -/
theorem isIso_nearbyToVanishingStalk
    (hB : IsZero ((P).obj (T).obj₁)) : IsIso ((P).map (T).mor₂) := by
  have h := (P).map_distinguished T (chosenCoconeTriangle_distinguished _)
  exact (Triangle.isZero₁_iff_isIso₂ _ h).1 hB

/-- At a rational point where the special stalk vanishes, the second arrow of the
specialization triangle identifies the nearby and vanishing stalks. -/
def nearbyToVanishingStalkIso
    (hB : IsZero ((P).obj (T).obj₁)) : (P).obj (T).obj₂ ≅ (P).obj (T).obj₃ := by
  letI := isIso_nearbyToVanishingStalk Λ B x₀ hx₀ hB
  exact asIso ((P).map (T).mor₂)

end Vanishing

end Langlands.Henniart.Laumon
