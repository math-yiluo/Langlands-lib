import Langlands.Correspondence.Laumon.VanishingStalkFromNearby

/-!
# Equivariance of the nearby-to-vanishing map on a rational stalk

A map of complexes on the strict special fibre that intertwines semilinear
maps for `σ` also intertwines the induced actions on the stalk coefficient
complexes at the lift of a rational point. The second square of the
semilinear morphism of specialization triangles is such a square for the
nearby-to-vanishing arrow. When the special stalk vanishes, the arrow
therefore gives an equivariant isomorphism of stalk cohomology.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option quotPrecheck false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

local notation "DΛ[" L "," X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj L X))

section Point

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  {F : Type u} [CommRing F] (y : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)

local notation "Py" => L((y)^*⟦Λ⟧)

/-- A map of complexes on the strict special fibre whose stalk at a point is
invertible induces an isomorphism of stalk cohomology. -/
def pointStalkCohomologyIsoOfIsIso {C C' : DΛ[Λ,strictChartSpecial (endStrictRingHom k) f]}
    (g : C ⟶ C') (hg : IsIso ((Py).map g)) (n : ℤ) :
    pointStalkCohomology Λ f C y n ≅ pointStalkCohomology Λ f C' y n :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).mapIso
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.mapIso
      (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).mapIso (@asIso _ _ _ _ ((Py).map g) hg)))

theorem pointStalkCohomologyIsoOfIsIso_hom
    {C C' : DΛ[Λ,strictChartSpecial (endStrictRingHom k) f]}
    (g : C ⟶ C') (hg : IsIso ((Py).map g)) (n : ℤ) :
    (pointStalkCohomologyIsoOfIsIso Λ y g hg n).hom =
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointComplexMap Λ ((Py).map g)) := by
  simp only [pointStalkCohomologyIsoOfIsIso, Functor.mapIso_hom, asIso_hom]

/-- The isomorphism of stalk cohomology induced by a map intertwining the
semilinear maps for `σ` intertwines the actions of `σ`. -/
theorem pointStalkCohomologyIsoOfIsIso_equivariant
    {C C' : DΛ[Λ,strictChartSpecial (endStrictRingHom k) f]}
    (actC : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (actC' : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    (g : C ⟶ C') (hg : IsIso ((Py).map g)) (n : ℤ) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
    (τ : F →+* F)
    (hy : y ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ y)
    (w : actC σ hσ ≫ g = L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map g ≫ actC' σ hσ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointStalkAction Λ f C actC y σ hσ τ hy) ≫
          (pointStalkCohomologyIsoOfIsIso Λ y g hg n).hom =
      (pointStalkCohomologyIsoOfIsIso Λ y g hg n).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (pointStalkAction Λ f C' actC' y σ hσ τ hy) := by
  rw [pointStalkCohomologyIsoOfIsIso_hom]
  have h := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
    (pointStalkAction_naturality Λ y σ hσ τ hy actC actC' g w)
  exact (Functor.map_comp _ _ _).symm.trans (h.trans (Functor.map_comp _ _ _))

end Point

section Rational

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}

/-- The action at the lift of a rational point is the point-stalk action with the
residue Galois map. -/
theorem rationalPointStalkAction_eq_pointStalkAction
    (C : DΛ[Λ,strictChartSpecial (endStrictRingHom k) f])
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k)) :
    rationalPointStalkAction (f := f) Λ C act x₀ hx₀ σ =
      pointStalkAction Λ f C act (F := strictResidueRing k) (rationalStrictChartPoint x₀ hx₀) σ
        (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
        (rationalStrictChartPoint_galois x₀ hx₀ σ) :=
  rfl

end Rational

section Vanishing

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k))) (B : DΛ[Λ,X])

local notation "ι₀" => endStrictRingHom k
local notation "T" => chartVanishingTriangle Λ f (strictChartPullback Λ ι₀ f B)

/-- The canonical arithmetic action on nearby cycles, on the second vertex of the
chosen specialization triangle. -/
def nearbyCyclesTriangleAction (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (T).obj₂ ⟶ (T).obj₂ :=
  nearbyCyclesAction Λ f B σ hσ

variable {f}
  (act : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
      (vanishingCycles Λ (ι := endStrictRingHom k) f B) ⟶
      vanishingCycles Λ (ι := endStrictRingHom k) f B)

/-- For an action compatible with the specialization triangle, the nearby-to-vanishing
arrow intertwines the canonical nearby action and the given vanishing action. -/
theorem nearbyToVanishing_semilinear_of_isAction
    (hAct : IsVanishingCyclesAction (ι := ι₀) Λ f B act)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀) :
    nearbyCyclesTriangleAction Λ f B σ hσ ≫ (T).mor₂ =
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (T).mor₂ ≫ act σ hσ := by
  let U := L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
  let Δ := T
  have hTri : ∃ θ : U.mapTriangle.obj Δ ⟶ Δ,
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧
        θ.hom₂ = nearbyCyclesAction Λ f B σ hσ ∧ θ.hom₃ = act σ hσ :=
    hAct.1 σ hσ
  obtain ⟨θ, _, h₂, h₃⟩ := hTri
  have w : L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (T).mor₂ ≫ θ.hom₃ =
      θ.hom₂ ≫ (T).mor₂ := θ.comm₂
  exact (congrArg (· ≫ (T).mor₂) h₂.symm).trans
    (w.symm.trans (congrArg (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (T).mor₂ ≫ ·) h₃))

variable {F : Type u} [CommRing F] (y : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)

/-- At a point where the special restriction vanishes, the nearby-to-vanishing arrow has
invertible stalk. -/
theorem isIso_pointMap_vanishingTriangle_mor₂
    (hB : IsZero (L((y)^*⟦Λ⟧).obj (L(((traitNearbyModel ι₀ f).i)^*⟦Λ⟧).obj
      (strictChartPullback Λ ι₀ f B)))) :
    IsIso (L((y)^*⟦Λ⟧).map (T).mor₂) := by
  have h := (L((y)^*⟦Λ⟧)).map_distinguished T (chosenCoconeTriangle_distinguished _)
  exact (Triangle.isZero₁_iff_isIso₂ _ h).1 hB

end Vanishing

end Langlands.Henniart.Laumon
