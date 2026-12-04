import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.LocalFourierKernelSpecialStalk
import Langlands.Correspondence.Laumon.PointStalkGalois
import Langlands.Correspondence.Laumon.EndRingSimplePoints
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarShift

/-!
# Independence of the vanishing-cycles maps on the local Fourier stalk

At the closed pair, the special term of the vanishing-cycles triangle vanishes. The nearby
term consequently determines the maps and action on the vanishing stalk.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

set_option quotPrecheck false

local notation "c" => localFourierChart k
local notation "ι" => endStrictRingHom k
local notation "p" => strictChartProjection ι c
local notation "i" => (traitNearbyModel ι c).i
local notation "x" => localFourierStrictPoint k

section Pullback

variable (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]

local notation "DMod[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj R X))

set_option maxHeartbeats 80000 in
private theorem isZero_pullback_square {X Y : Scheme.{u}} {a : X ⟶ Y} {s : Y ⟶ Y}
    {r : X ⟶ X} (h : a ≫ s = r ≫ a) {M : DMod[Y]} (hz : IsZero (L((a)^*⟦R⟧).obj M)) :
    IsZero (L((a)^*⟦R⟧).obj (L((s)^*⟦R⟧).obj M)) :=
  (L((r)^*⟦R⟧).map_isZero hz).of_iso ((pullbackSquareComparison R (CommSq.mk h)).symm.app M)

end Pullback

/-- Two morphisms of triangles with the same second component have the same third component
after a functor that inverts the second morphism of the source triangle. -/
theorem map_triangleHom₃_eq_of_isIso {C D : Type*} [Category C] [Category D] [HasShift C ℤ]
    (F : C ⥤ D) {T T' : Triangle C} (a b : T ⟶ T') (h : a.hom₂ = b.hom₂)
    (hi : IsIso (F.map T.mor₂)) : F.map a.hom₃ = F.map b.hom₃ := by
  have := hi
  apply (cancel_epi (F.map T.mor₂)).mp
  rw [← F.map_comp, ← F.map_comp, a.comm₂, b.comm₂, h]

section PointStalk

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι' : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}
  (C : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι' f)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι' f))))
  {F : Type u} [CommRing F] (y : Spec (.of F) ⟶ strictChartSpecial ι' f)

/-- The point-stalk action depends on the action maps only through their pullbacks to the
point. -/
theorem pointStalkAction_congr
    (act act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι' = ι'),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι' = ι')
    (τ : F →+* F) (hy : y ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ y)
    (h : L((y)^*⟦Λ⟧).map (act σ hσ) = L((y)^*⟦Λ⟧).map (act' σ hσ)) :
    pointStalkAction Λ f C act y σ hσ τ hy = pointStalkAction Λ f C act' y σ hσ τ hy := by
  rw [pointStalkAction_eq_transport, pointStalkAction_eq_transport]
  unfold pointStalkSemilinearTransport
  rw [h]

variable {C} in
/-- Two functorial systems of vanishing-cycles maps agree after a functor that inverts the
nearby-to-vanishing map of the source triangle. -/
theorem VanishingCyclesMaps.map_map_eq_of_isFunctorial (S S' : VanishingCyclesMaps ι' f)
    (hS : S.IsFunctorial) (hS' : S'.IsFunctorial)
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι' f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart ι' f)))} (g : K ⟶ K')
    {Y : Type*} [Category Y] (G : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι' f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChartSpecial ι' f))) ⥤ Y)
    (hi : IsIso (G.map (chartVanishingTriangle Λ f K).mor₂)) :
    G.map (S.map Λ g) = G.map (S'.map Λ g) := by
  obtain ⟨a, -, ha₂, ha₃⟩ := hS.1 Λ g
  obtain ⟨b, -, hb₂, hb₃⟩ := hS'.1 Λ g
  rw [← ha₃, ← hb₃]
  exact map_triangleHom₃_eq_of_isIso G a b (ha₂.trans hb₂.symm) hi

variable {C} in
/-- Two equivariant systems of vanishing-cycles maps have actions that agree after a functor
that inverts the pulled-back nearby-to-vanishing map. -/
theorem VanishingCyclesMaps.map_act_eq_of_isEquivariant (S S' : VanishingCyclesMaps ι' f)
    (hS : S.IsEquivariant) (hS' : S'.IsEquivariant)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι' = ι')
    {Y : Type*} [Category Y] (G : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι' f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChartSpecial ι' f))) ⥤ Y)
    (hi : IsIso (G.map ((L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).mapTriangle.obj
      (chartVanishingTriangle Λ f (strictChartPullback Λ ι' f B))).mor₂))) :
    G.map (S.act Λ B σ hσ) = G.map (S'.act Λ B σ hσ) := by
  obtain ⟨a, -, ha₂, ha₃⟩ := (hS.1 Λ B).1 σ hσ
  obtain ⟨b, -, hb₂, hb₃⟩ := (hS'.1 Λ B).1 σ hσ
  rw [← ha₃, ← hb₃]
  exact map_triangleHom₃_eq_of_isIso G a b (ha₂.trans hb₂.symm) hi

set_option maxHeartbeats 200000 in
/-- Two equivariant systems of vanishing-cycles maps have the same action maps at a point where
the pulled-back special term vanishes. -/
theorem VanishingCyclesMaps.map_act_eq_of_isZero (S S' : VanishingCyclesMaps ι' f)
    (hS : S.IsEquivariant) (hS' : S'.IsEquivariant)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι' = ι')
    (hz : IsZero (L((y)^*⟦Λ⟧).obj (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
      (chartVanishingTriangle Λ f (strictChartPullback Λ ι' f B)).obj₁))) :
    L((y)^*⟦Λ⟧).map (S.act Λ B σ hσ) = L((y)^*⟦Λ⟧).map (S'.act Λ B σ hσ) :=
  VanishingCyclesMaps.map_act_eq_of_isEquivariant Λ S S' hS hS' B σ hσ L((y)^*⟦Λ⟧)
    (((L((y)^*⟦Λ⟧).mapTriangle.obj (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).mapTriangle.obj
      (chartVanishingTriangle Λ f (strictChartPullback Λ ι' f B)))).isZero₁_iff_isIso₂
        (L((y)^*⟦Λ⟧).map_distinguished _ (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map_distinguished _
          (chosenCoconeTriangle_distinguished _)))).mp hz)

end PointStalk

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "η" => puncturedEnd k FourierEnd.zero

private abbrev localFourierTriangle (C : DΛ[η]) :=
  chartVanishingTriangle Λ c (L((p)^*⟦Λ⟧).obj ((localFourierKernel ℓ ψ φ).obj C))

set_option maxHeartbeats 200000 in
private theorem isIso_localFourierNearbyToVanishingAtPoint (C : DΛ[η]) :
    IsIso (L((x)^*⟦Λ⟧).map (localFourierTriangle ℓ ψ φ C).mor₂) :=
  ((L((x)^*⟦Λ⟧).mapTriangle.obj (localFourierTriangle ℓ ψ φ C)).isZero₁_iff_isIso₂
    (L((x)^*⟦Λ⟧).map_distinguished _ (chosenCoconeTriangle_distinguished _))).mp
    (isZero_localFourierKernel_specialStalk ℓ ψ φ C)

set_option maxHeartbeats 200000 in
/-- At the closed pair, the vanishing-cycles map of a compatible system on the transformed
kernel depends only on the morphism of inputs. -/
theorem map_localFourierVanishingMap_eq_of_systems (S S' : LocalFourierSystem k)
    {C C' : DΛ[η]} (g : C ⟶ C') :
    L((x)^*⟦Λ⟧).map (S.1.map Λ (L((p)^*⟦Λ⟧).map ((localFourierKernel ℓ ψ φ).map g))) =
      L((x)^*⟦Λ⟧).map (S'.1.map Λ (L((p)^*⟦Λ⟧).map ((localFourierKernel ℓ ψ φ).map g))) :=
  VanishingCyclesMaps.map_map_eq_of_isFunctorial Λ S.1 S'.1 S.2.1 S'.2.1 _ L((x)^*⟦Λ⟧)
    (isIso_localFourierNearbyToVanishingAtPoint ℓ ψ φ C)

set_option maxHeartbeats 200000 in
/-- The map of local Fourier stalks depends only on the morphism of inputs. -/
theorem localFourierStalkMap_eq_of_systems (S S' : LocalFourierSystem k)
    {C C' : DΛ[η]} (g : C ⟶ C') :
    localFourierStalkMap ℓ ψ φ S g = localFourierStalkMap ℓ ψ φ S' g :=
  congrArg (fun m => (DerivedCategory.homologyFunctor _ 1).map (pointComplexMap Λ m))
    (map_localFourierVanishingMap_eq_of_systems ℓ ψ φ S S' g)

set_option maxHeartbeats 200000 in
private theorem isZero_localFourierSpecialPoint_galois (C : DΛ[η])
    (σ : Gal(endGenericClosure k/endField k)) :
    IsZero (L((x)^*⟦Λ⟧).obj (L((strictChartSpecialGalois c σ
      (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).obj (localFourierTriangle ℓ ψ φ C).obj₁)) :=
  isZero_pullback_square Λ (rationalStrictChartPoint_galois (localFourierClosedPoint k)
    (localFourierClosedPoint_chart k) σ) (isZero_localFourierKernel_specialStalk ℓ ψ φ C)

set_option maxHeartbeats 200000 in
/-- At the closed pair, the action maps of a compatible system on the vanishing cycles of the
transformed kernel do not depend on the system. -/
theorem map_localFourierVanishingAct_eq_of_systems (S S' : LocalFourierSystem k) (C : DΛ[η])
    (σ : Gal(endGenericClosure k/endField k)) :
    L((x)^*⟦Λ⟧).map (S.1.act Λ ((localFourierKernel ℓ ψ φ).obj C) σ
        (strictRingGalois_comp_endStrictRingHom σ)) =
      L((x)^*⟦Λ⟧).map (S'.1.act Λ ((localFourierKernel ℓ ψ φ).obj C) σ
        (strictRingGalois_comp_endStrictRingHom σ)) :=
  VanishingCyclesMaps.map_act_eq_of_isZero Λ x S.1 S'.1 S.2.2.1 S'.2.2.1 _ σ
    (strictRingGalois_comp_endStrictRingHom σ) (isZero_localFourierSpecialPoint_galois ℓ ψ φ C σ)

set_option maxHeartbeats 200000 in
/-- The arithmetic action on a local Fourier stalk is independent of the compatible system. -/
theorem localFourierStalkAction_eq_of_systems (S S' : LocalFourierSystem k) (C : DΛ[η])
    (σ : Gal(endGenericClosure k/endField k)) :
    localFourierStalkAction ℓ ψ φ S C σ = localFourierStalkAction ℓ ψ φ S' C σ :=
  congrArg ((DerivedCategory.homologyFunctor _ 1).map)
    (pointStalkAction_congr Λ _ x (S.1.act Λ ((localFourierKernel ℓ ψ φ).obj C))
      (S'.1.act Λ ((localFourierKernel ℓ ψ φ).obj C)) σ (strictRingGalois_comp_endStrictRingHom σ)
      (strictResidueGalois (k := k) σ)
      (rationalStrictChartPoint_galois (localFourierClosedPoint k)
        (localFourierClosedPoint_chart k) σ)
      (map_localFourierVanishingAct_eq_of_systems ℓ ψ φ S S' C σ))

/-- Any two compatible systems give the same local Fourier stalk map on every morphism of inputs
and the same arithmetic action on every local Fourier stalk. -/
def IsLocalFourierStalkCanonical : Prop :=
  ∀ S S' : LocalFourierSystem k,
    (∀ {C C' : DΛ[η]} (g : C ⟶ C'),
      localFourierStalkMap ℓ ψ φ S g = localFourierStalkMap ℓ ψ φ S' g) ∧
    ∀ (C : DΛ[η]) (σ : Gal(endGenericClosure k/endField k)),
      localFourierStalkAction ℓ ψ φ S C σ = localFourierStalkAction ℓ ψ φ S' C σ

theorem isLocalFourierStalkCanonical : IsLocalFourierStalkCanonical (k := k) ℓ ψ φ :=
  fun S S' => ⟨fun g => localFourierStalkMap_eq_of_systems ℓ ψ φ S S' g,
    fun C σ => localFourierStalkAction_eq_of_systems ℓ ψ φ S S' C σ⟩

end Langlands.Henniart.Laumon

namespace Langlands.Henniart.Laumon

/-- For every finite field `k`, prime `ℓ` different from its characteristic, additive character
`ψ` and phase `φ`, the local Fourier stalk maps and arithmetic actions do not depend on the
compatible system of vanishing-cycles maps. -/
def LocalFourierStalkCanonicityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase), IsLocalFourierStalkCanonical ℓ ψ φ

theorem localFourierStalkCanonicity : LocalFourierStalkCanonicityStatement.{u} :=
  fun _ _ _ ℓ _ _ ψ φ => isLocalFourierStalkCanonical ℓ ψ φ

end Langlands.Henniart.Laumon
