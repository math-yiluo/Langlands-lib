import WeilConjectures.SixFunctors.ProEtale.ModuleObject.GaloisActionModule
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.GaloisActionUnitTransportInputs

/-! # The finite étale Galois trace after pullback -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open MonoidalCategory MonObj
open scoped CategoryTheory.Functor CategoryTheory.Obj CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private abbrev Derived (W : Scheme.{u}) :=
  DerivedCategory
    (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj Λ W))
local notation "D[" W "]" => Derived Λ W
local notation "U[" g "]" => L((g)^*⟦Λ⟧)
local notation "R[" g "]" => R((g)_*⟦Λ⟧)
local notation "A[" g "]" => derivedUpperStarLowerStarAdjunction Λ g

private theorem transport_comp_counit {D E E' : Type*} [Category D] [Category E] [Category E']
    {U : D ⥤ E} {F : E ⥤ D} {V : E ⥤ E'} {G : E' ⥤ E}
    {W : D ⥤ E'} {H : E' ⥤ D} (a : U ⊣ F) (b : V ⊣ G) (d : W ⊣ H)
    (c : W ≅ U ⋙ V) (M : D) :
    W.map (F.map (b.unit.app (U.obj M)) ≫
        (conjugateEquiv (a.comp b) d c.hom).app (V.obj (U.obj M)) ≫
        H.map (c.inv.app M)) ≫ d.counit.app (W.obj M) =
      c.hom.app (F.obj (U.obj M)) ≫ V.map (a.counit.app (U.obj M)) ≫ c.inv.app M := by
  rw [unitTransport_app_eq_unit_comp a b d c]
  simpa only [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] using
    (d.homEquiv (F.obj (U.obj M)) (W.obj M)).symm_apply_apply
      (c.hom.app (F.obj (U.obj M)) ≫ V.map (a.counit.app (U.obj M)) ≫ c.inv.app M)

set_option maxHeartbeats 300000 in
/-- The transpose of the derived unit transport is the pullback of the counit
along the transporting morphism, with the pullback composition comparisons. -/
theorem derivedUnitTransport_comp_counit {X Y Y' : Scheme.{u}} (s : Y' ⟶ Y)
    (g : Y ⟶ X) {g' : Y' ⟶ X} (h : s ≫ g = g') (M : D[X]) :
    (U[g']).map (derivedUnitTransport Λ s h h M) ≫
        (A[g']).counit.app ((U[g']).obj M) =
      (leftDerivedUpperStarCompOfEq Λ h).hom.app ((R[g]).obj ((U[g]).obj M)) ≫
        (U[s]).map ((A[g]).counit.app ((U[g]).obj M)) ≫
        (leftDerivedUpperStarCompOfEq Λ h).inv.app M := by
  subst g'
  rw [derivedUnitTransport_eq_conjugate]
  exact transport_comp_counit (A[g]) (A[s]) (A[s ≫ g])
    (leftDerivedUpperStarCompOfEq Λ rfl) M

variable {X Y : Scheme.{u}} (g : Y ⟶ X) [IsFinite g] [Etale g] [Surjective g]
  {Γ : Type u} {ρ : Γ → (Y ⟶ Y)} (hρ : ∀ a, ρ a ≫ g = g)

set_option maxHeartbeats 300000 in
/-- The pullback of a deck action followed by the counit is evaluation at the translated sheet. -/
theorem derivedGaloisAction_comp_counit (a : Γ) [IsIso (ρ a)] (M : D[X]) :
    (U[g]).map ((derivedGaloisAction Λ g hρ a).app M) ≫ (A[g]).counit.app ((U[g]).obj M) =
      (leftDerivedUpperStarCompOfEq Λ (hρ a)).hom.app ((R[g]).obj ((U[g]).obj M)) ≫
        (U[ρ a]).map ((A[g]).counit.app ((U[g]).obj M)) ≫
        (leftDerivedUpperStarCompOfEq Λ (hρ a)).inv.app M := by
  rw [← derivedUnitTransport_eq_derivedGaloisAction_app Λ g hρ a a
    (unitTransportHomotopyCompatible Λ _ _) (galoisAction_eq_unitTransport Λ g hρ a) M]
  exact derivedUnitTransport_comp_counit Λ (ρ a) g (hρ a) M

private theorem map_trace_of_norm {D E I : Type*} [Category D] [Category E] [Fintype I]
    [Preadditive D] [Preadditive E] {U : D ⥤ E} {R : E ⥤ D} [U.Additive] (a : U ⊣ R)
    (M : D) (t : R.obj (U.obj M) ⟶ M) (d : I → (R.obj (U.obj M) ⟶ R.obj (U.obj M)))
    (h : t ≫ a.unit.app M = ∑ i, d i) :
    U.map t = ∑ i, U.map (d i) ≫ a.counit.app (U.obj M) := by
  have hm := congrArg (fun m => U.map m ≫ a.counit.app (U.obj M)) h
  simpa only [Functor.map_comp, Category.assoc, a.left_triangle_components, Category.comp_id,
    Functor.map_sum, Preadditive.sum_comp] using hm

/-- After applying the inverse image of a finite étale Galois covering, its derived trace
is the sum of the translates of the ordinary adjunction counit. -/
def DerivedGaloisTracePullbackStatement
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y : Scheme.{u}} (g : Y ⟶ X) [IsFinite g] [Etale g] [Surjective g]
    {Γ : Type u} {ρ : Γ → (Y ⟶ Y)} (hρ : ∀ a, ρ a ≫ g = g)
    [Group Γ] [Fintype Γ] [∀ a, IsIso (ρ a)]
    (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b)) (hgal : ProEtale.IsGaloisAction g ρ)
    (M : Derived Λ X) : Prop :=
  L((g)^*⟦Λ⟧).map ((derivedGaloisTrace Λ g hρ hmul hgal).app M) =
    ∑ a, (leftDerivedUpperStarCompOfEq Λ (hρ a)).hom.app (R((g)_*⟦Λ⟧).obj (L((g)^*⟦Λ⟧).obj M)) ≫
      L((ρ a)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ g).counit.app (L((g)^*⟦Λ⟧).obj M)) ≫
        (leftDerivedUpperStarCompOfEq Λ (hρ a)).inv.app M

set_option maxHeartbeats 300000 in
/-- Pull back the norm formula and apply the counit. The triangle identity removes the unit. -/
theorem derivedGaloisTrace_pullback [Group Γ] [Fintype Γ] [∀ a, IsIso (ρ a)]
    (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b)) (hgal : ProEtale.IsGaloisAction g ρ) (M : D[X]) :
    DerivedGaloisTracePullbackStatement Λ g hρ hmul hgal M := by
  have := (A[g]).left_adjoint_additive
  have h := congr_app (derivedGaloisTrace_comp_derivedUnit Λ g hρ hmul hgal) M
  simp only [NatTrans.comp_app, NatTrans.app_sum] at h
  unfold DerivedGaloisTracePullbackStatement
  rw [map_trace_of_norm (A[g]) M _ _ h]
  exact Finset.sum_congr rfl fun a _ => derivedGaloisAction_comp_counit Λ g hρ a M

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
