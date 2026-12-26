import Langlands.Endoscopy.Weighted.FacetFrobeniusActionTransport
import Langlands.Endoscopy.Weighted.FrobeniusRootsAction

/-! # Descent of the roots-of-unity action to a Frobenius form -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie
open Langlands.GroupScheme.FrobeniusPointRelation

universe i x y r

set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

namespace GeometricGrading.Form

variable {Γ : GeometricGrading t v w} (E : Γ.Form)

/-- The automorphism `ψ⁻¹ ∘ θ ∘ ψ` of the base change of the form. -/
def transportedAut : Aut (extG E.G) :=
  Aut.autMulEquivOfIso E.ψ.symm Γ.θ

theorem transportedAut_pow (n : ℕ) :
    E.transportedAut ^ n = Aut.autMulEquivOfIso E.ψ.symm (Γ.θ ^ n) :=
  (map_pow _ _ _).symm

theorem transportedAut_order : E.transportedAut ^ Γ.m = 1 := by
  rw [transportedAut_pow, Γ.order, map_one]

theorem transportedAut_hom :
    E.transportedAut.asIso.hom = E.ψ.hom ≫ Γ.θ.asIso.hom ≫ E.ψ.inv :=
  rfl

theorem onPoints_inv_hom (z : Lie.AffinePoints Γ.S.G kbar) :
    onPoints E.ψ.hom.hom.hom kbar (onPoints E.ψ.inv.hom.hom kbar z) = z := by
  rw [← FrobeniusRootsAction.onPoints_comp]
  change onPoints (E.ψ.inv ≫ E.ψ.hom).hom.hom kbar z = z
  rw [Iso.inv_hom_id]
  exact FrobeniusRootsAction.onPoints_id z

theorem onPoints_hom_inv (z : Lie.AffinePoints E.G kbar) :
    onPoints E.ψ.inv.hom.hom kbar (onPoints E.ψ.hom.hom.hom kbar z) = z := by
  rw [← FrobeniusRootsAction.onPoints_comp]
  change onPoints (E.ψ.hom ≫ E.ψ.inv).hom.hom kbar z = z
  rw [Iso.hom_inv_id]
  exact FrobeniusRootsAction.onPoints_id z

theorem onPoints_hom_injective : Function.Injective (onPoints E.ψ.hom.hom.hom kbar) :=
  Function.LeftInverse.injective E.onPoints_hom_inv

theorem onPoints_transportedAut_pow (n : ℕ) (z : Lie.AffinePoints E.G kbar) :
    onPoints E.ψ.hom.hom.hom kbar
        (onPoints (FiniteOrderAction.powHom E.transportedAut n) kbar z) =
      onPoints (FiniteOrderAction.powHom Γ.θ n) kbar (onPoints E.ψ.hom.hom.hom kbar z) := by
  have h : FiniteOrderAction.powHom E.transportedAut n =
      E.ψ.hom.hom.hom ≫ FiniteOrderAction.powHom Γ.θ n ≫ E.ψ.inv.hom.hom := by
    rw [FiniteOrderAction.powHom, transportedAut_pow]
    rfl
  rw [h, FrobeniusRootsAction.onPoints_comp, FrobeniusRootsAction.onPoints_comp,
    onPoints_inv_hom]

theorem arithmeticFrobenius_eq [Fintype k] :
    arithmeticFrobenius k = FrobeniusTensorDescent.frobenius k kbar := by
  unfold arithmeticFrobenius FrobeniusTensorDescent.frobenius
  congr
  exact Subsingleton.elim _ _

theorem arithmeticFrobenius_smul [Fintype k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (z : GeometricLie.Points kbar G) :
    arithmeticFrobenius k • z =
      Lie.affineMap G (FrobeniusTensorDescent.frobenius k kbar).toAlgHom z := by
  rw [← arithmeticFrobenius_eq]
  rfl

/-- The transported automorphism satisfies `σ ∘ θ = θ ^ q ∘ σ` on geometric points. -/
theorem frobeniusRelation [Fintype k] :
    FrobeniusRootsAction.FrobeniusRelation E.transportedAut := by
  intro z
  apply E.onPoints_hom_injective
  have hE : ∀ x : Lie.AffinePoints E.G kbar,
      onPoints E.ψ.hom.hom.hom kbar (arithmeticFrobenius k • x) =
        Γ.twistPoints (arithmeticFrobenius k • onPoints E.ψ.hom.hom.hom kbar x) :=
    E.frobenius
  have hΓ : ∀ x : Lie.AffinePoints Γ.S.G kbar,
      Γ.twistPoints (arithmeticFrobenius k • onPoints (FiniteOrderAction.powHom Γ.θ 1) kbar x) =
        onPoints (FiniteOrderAction.powHom Γ.θ (Nat.card k)) kbar
          (Γ.twistPoints (arithmeticFrobenius k • x)) := by
    intro x
    rw [FiniteOrderAction.powHom_one]
    exact Γ.frobeniusPoints x
  rw [← arithmeticFrobenius_smul, ← arithmeticFrobenius_smul]
  calc onPoints E.ψ.hom.hom.hom kbar (arithmeticFrobenius k •
        onPoints (FiniteOrderAction.powHom E.transportedAut 1) kbar z)
      = Γ.twistPoints (arithmeticFrobenius k • onPoints E.ψ.hom.hom.hom kbar
          (onPoints (FiniteOrderAction.powHom E.transportedAut 1) kbar z)) := hE _
    _ = Γ.twistPoints (arithmeticFrobenius k •
          onPoints (FiniteOrderAction.powHom Γ.θ 1) kbar (onPoints E.ψ.hom.hom.hom kbar z)) := by
        rw [onPoints_transportedAut_pow]
    _ = onPoints (FiniteOrderAction.powHom Γ.θ (Nat.card k)) kbar
          (Γ.twistPoints (arithmeticFrobenius k • onPoints E.ψ.hom.hom.hom kbar z)) := hΓ _
    _ = onPoints E.ψ.hom.hom.hom kbar (onPoints
          (FiniteOrderAction.powHom E.transportedAut (Fintype.card k)) kbar
          (arithmeticFrobenius k • z)) := by
        rw [← hE, onPoints_transportedAut_pow, Nat.card_eq_fintype_card]

end GeometricGrading.Form

/-- On every Frobenius form of a geometric cyclic grading, the action of the roots of unity
through `θ` and its full fixed group descend. -/
theorem frobeniusAction : FrobeniusActionStatement.{i,x,y,r} := by
  intro D W R k _ _ t v w Γ E
  let _ : Fintype k := Fintype.ofFinite k
  have : Smooth E.G.X.hom := E.reductive.smooth
  obtain ⟨a, ha⟩ := FrobeniusRootsAction.exists_action Γ.primitive E.transportedAut
    E.transportedAut_order E.frobeniusRelation
  exact E.nonempty_action_of_rootTwist a (ha.trans E.transportedAut_hom)

end Langlands.Endoscopy.Weighted.Facet
