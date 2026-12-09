import Langlands.AbelianScheme.LieFunctor
import Langlands.Geometry.FormalGroup.DieudonneStatement
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.WittVector.Complete

/-! # The cotangent comparison in contravariant Dieudonné theory -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p
local notation "W" => WittVector p k

namespace PDivisibleGroup

private def cotangentSheafFunctor : Towerᵒᵖ ⥤ (S).Modules where
  obj G := GroupScheme.cotangentAtIdentity (G.unop.inclusions.obj 1).toGrp
  map f := GroupScheme.cotangentMap (CommGroupScheme.groupHom (f.unop.app 1))
  map_id G := by
    change GroupScheme.cotangentMap (CommGroupScheme.groupHom (Hom.app (𝟙 G.unop) 1)) = _
    rw [Hom.id_app]
    exact GroupScheme.cotangentMap_id _
  map_comp f g := by
    change GroupScheme.cotangentMap (CommGroupScheme.groupHom ((g.unop ≫ f.unop).app 1)) = _
    rw [Hom.comp_app]
    exact GroupScheme.cotangentMap_comp _ _

/-- Cotangent spaces from the first positive level, with pullback along tower morphisms. -/
def cotangentFunctor : Towerᵒᵖ ⥤ ModuleCat.{u} k :=
  cotangentSheafFunctor ⋙ SheafOfModules.evaluation (S).ringCatSheaf (Opposite.op ⊤) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

/-- The cotangent space at the origin of a `p`-divisible group over a field. -/
abbrev CotangentSpace (G : Tower) : Type u :=
  cotangentFunctor.obj (Opposite.op G)

end PDivisibleGroup

variable [CharP k p] [PerfectRing k p]

local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩

namespace DieudonneModule

/-- The quotient of a Dieudonné module by the image of its semilinear Frobenius. -/
abbrev FrobeniusQuotient (M : DieudonneModule p k) : Type u :=
  M.X ⧸ LinearMap.range M.F

/-- Since `FV = p`, the scalar action on the Frobenius quotient factors through `W(k)/p ≃ k`. -/
instance (M : DieudonneModule p k) : Module k M.FrobeniusQuotient := by
  letI : Module (W ⧸ Ideal.span {(p : W)}) M.FrobeniusQuotient :=
    ((Module.isTorsionBy_quotient_iff (LinearMap.range M.F) (p : W)).mpr
      fun x => ⟨M.V x, M.FV x⟩).module
  exact Module.compHom M.FrobeniusQuotient
    (WittVector.quotientPEquiv (p := p) (k := k)).symm.toRingHom

end DieudonneModule

namespace DieudonneRealization

/-- The Frobenius quotients are naturally isomorphic to the cotangent spaces.
The naturality equation is evaluated on representatives of the quotient. -/
def CompatibleWithCotangent (D : DieudonneRealization p k) : Prop :=
  ∃ e : ∀ G : Tower, (D.obj G).FrobeniusQuotient ≃ₗ[k] G.CotangentSpace,
    ∀ (G H : Tower) (f : G ⟶ H) (x : (D.obj H).X),
      e G ((LinearMap.range (D.obj G).F).mkQ ((D.mapHom G H f).val x)) =
        (PDivisibleGroup.cotangentFunctor.map f.op)
          (e H ((LinearMap.range (D.obj H).F).mkQ x))

end DieudonneRealization

/-- Contravariant Dieudonné theory over perfect fields, with Serre duality,
perfect base change and the natural cotangent comparison. -/
def PDivisibleDieudonneTangentStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (D : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], DieudonneRealization p k),
      (∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], (D k).CompatibleWithDual) ∧
      (∀ (k K : Type u) [Field k] [Field K] [CharP k p] [CharP K p]
        [PerfectRing k p] [PerfectRing K p] [Algebra k K],
        (D k).CompatibleWithBaseChange (D K)) ∧
      ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], (D k).CompatibleWithCotangent

end Langlands
