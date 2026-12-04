import Langlands.Cohomology.DerivedComparison
import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.AlgebraicGeometry.Picard.UnitSheafPushforward
import Mathlib.Topology.Sheaves.Functors

/-! # Ordinary sheaf cohomology under a homeomorphism -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.Picard

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.SheafCohomologyHomeomorph

variable {X Y : TopCat.{u}} (e : X ≅ Y) (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "JX" => Opens.grothendieckTopology X
set_option hygiene false in
local notation "JY" => Opens.grothendieckTopology Y
set_option hygiene false in
local notation "ΓX" => Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := R)
set_option hygiene false in
local notation "ΓY" => Langlands.Sheaf.CompactSupport.globalSections (X := Y) (R := R)

private def globalSectionsIso :
    ΓX ≅ (UnitSheafPushforward.sheafPushforwardEquivalence (C := Mod) e).functor ⋙ ΓY :=
  NatIso.ofComponents (fun F => F.obj.mapIso (eqToIso (congrArg op (by ext x; simp))))
    (fun f => (f.hom.naturality _).symm)

/-- Pushforward by a homeomorphism leaves the ordinary cohomology module canonically isomorphic. -/
def ordinaryCohomologyIso (n : ℕ) :
    TopologicalDerivedSections.ordinaryCohomology X R n ≅
      TopCat.Sheaf.pushforward Mod e.hom ⋙ TopologicalDerivedSections.ordinaryCohomology Y R n := by
  let E := UnitSheafPushforward.sheafPushforwardEquivalence (C := Mod) e
  haveI : E.functor.Additive := ⟨fun {_ _} _ _ => rfl⟩
  haveI : E.functor.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms E.symm.toAdjunction
  exact (Functor.rightUnitor _).symm ≪≫ DerivedComparison.rightDerivedCompIso ΓX (𝟭 Mod)
    E.functor ΓY (Functor.rightUnitor ΓX ≪≫ globalSectionsIso e R) n

end Langlands.Cohomology.SheafCohomologyHomeomorph
