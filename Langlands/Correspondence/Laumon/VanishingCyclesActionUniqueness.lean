import Langlands.Correspondence.Laumon.NearbyCycleContinuity
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity

/-!
# Uniqueness of the arithmetic action on vanishing cycles at points with zero special stalk

An action on the vanishing cycles `Φ(B)` compatible with the vanishing-cycles triangle
(`IsVanishingCyclesAction`) is determined by its first two components only up to maps that factor
through the pulled-back special fibre `Li^* B^nr[1]`. So two such actions have the same stalk at a
point where the stalk of `Li^* B^nr` vanishes, and induce the same action on the stalk complex at
such a point.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι₀ : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- Two morphisms from the pulled-back vanishing-cycles triangle of `B` to itself with the same
second component differ, on the third component, by a map factoring through the third morphism
of the pulled-back triangle. -/
theorem exists_hom₃_sub_eq_mor₃_comp
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀)
    (θ₁ θ₂ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
        (chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)) ⟶
      chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B))
    (h₂ : θ₁.hom₂ = θ₂.hom₂) :
    ∃ g, θ₁.hom₃ - θ₂.hom₃ = ((L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
        (chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B))).mor₃ ≫ g := by
  have hT : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
      (chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)) ∈ distTriang _ :=
    (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).map_distinguished _
      (chosenCoconeTriangle_distinguished
        (chartSpecialization Λ f (strictChartPullback Λ ι₀ f B)))
  refine Triangle.yoneda_exact₃ _ hT _ ?_
  rw [Preadditive.comp_sub, θ₁.comm₂, θ₂.comm₂, h₂, sub_self]

/-- **Two compatible actions agree at points with zero special stalk.** If the stalk at `x` of the
pullback along `s_σ` of `Li^* B^nr` vanishes, any two actions on `Φ(B)` compatible with the
vanishing-cycles triangle have the same pullback along `x` at `σ`. -/
theorem leftDerivedUpperStar_map_eq_of_isVanishingCyclesAction
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    {φ₁ φ₂ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (vanishingCycles Λ f B) ⟶
        vanishingCycles Λ f B}
    (h₁ : IsVanishingCyclesAction Λ f B φ₁) (h₂ : IsVanishingCyclesAction Λ f B φ₂)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι₀ f)
    (hx : IsZero (L((x)^*⟦Λ⟧).obj (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
      (L(((traitNearbyModel ι₀ f).i)^*⟦Λ⟧).obj (strictChartPullback Λ ι₀ f B))))) :
    L((x)^*⟦Λ⟧).map (φ₁ σ hσ) = L((x)^*⟦Λ⟧).map (φ₂ σ hσ) := by
  obtain ⟨θ₁, -, e₂, e₃⟩ := h₁.1 σ hσ
  obtain ⟨θ₂, -, e₂', e₃'⟩ := h₂.1 σ hσ
  obtain ⟨g, hg⟩ := exists_hom₃_sub_eq_mor₃_comp Λ f B σ hσ θ₁ θ₂ (e₂.trans e₂'.symm)
  let G := L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
  let Y := L(((traitNearbyModel ι₀ f).i)^*⟦Λ⟧).obj (strictChartPullback Λ ι₀ f B)
  have hz : IsZero (L((x)^*⟦Λ⟧).obj ((shiftFunctor _ (1 : ℤ)).obj (G.obj Y))) :=
    ((shiftFunctor _ (1 : ℤ)).map_isZero hx).of_iso
      (((L((x)^*⟦Λ⟧)).commShiftIso (1 : ℤ)).app _)
  have hg0 : L((x)^*⟦Λ⟧).map g = 0 := hz.eq_zero_of_src _
  rw [← sub_eq_zero, ← Functor.map_sub, ← e₃, ← e₃', hg, Functor.map_comp, hg0, Limits.comp_zero]

/-- At the lift of a rational point, the stalk of the pullback along `s_σ` vanishes when the stalk
of the original complex does: the lift is carried to itself by `s_σ` up to an automorphism of
the point. -/
theorem isZero_leftDerivedUpperStar_galois_of_isZero
    {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    (Y : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))))
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (hY : IsZero (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).obj Y))
    (σ : Gal(endGenericClosure k/endField k)) :
    IsZero (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).obj
      (L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).obj Y)) := by
  have hτ : IsZero (L((Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)) ≫
      rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).obj Y) :=
    ((L((Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)))^*⟦Λ⟧)).map_isZero
      hY).of_iso ((leftDerivedUpperStarComp Λ (Spec.map (CommRingCat.ofHom
        (strictResidueGalois (k := k) σ))) (rationalStrictChartPoint (f := f) x₀ hx₀)).app Y)
  exact hτ.of_iso ((leftDerivedUpperStarCompOfEq Λ
    (rationalStrictChartPoint_galois x₀ hx₀ σ)).app Y).symm

/-- **Two compatible actions induce the same action on the stalk at a rational point** where the
stalk of the special fibre `Li^* B^nr` vanishes. -/
theorem rationalPointStalkAction_eq_of_isVanishingCyclesAction
    {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    {φ₁ φ₂ : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (vanishingCycles Λ f B) ⟶
        vanishingCycles Λ f B}
    (h₁ : IsVanishingCyclesAction Λ f B φ₁) (h₂ : IsVanishingCyclesAction Λ f B φ₂)
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (hB : IsZero (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).obj
      (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom k) f B))))
    (σ : Gal(endGenericClosure k/endField k)) :
    rationalPointStalkAction Λ (vanishingCycles Λ f B) φ₁ x₀ hx₀ σ =
      rationalPointStalkAction Λ (vanishingCycles Λ f B) φ₂ x₀ hx₀ σ :=
  pointStalkAction_congr Λ (vanishingCycles Λ f B)
    (rationalStrictChartPoint (f := f) x₀ hx₀) φ₁ φ₂ σ (strictRingGalois_comp_endStrictRingHom σ)
    (strictResidueGalois (k := k) σ) (rationalStrictChartPoint_galois x₀ hx₀ σ)
    (leftDerivedUpperStar_map_eq_of_isVanishingCyclesAction Λ f B h₁ h₂ σ
      (strictRingGalois_comp_endStrictRingHom σ) (rationalStrictChartPoint (f := f) x₀ hx₀)
      (isZero_leftDerivedUpperStar_galois_of_isZero Λ _ x₀ hx₀ hB σ))

end Langlands.Henniart.Laumon
