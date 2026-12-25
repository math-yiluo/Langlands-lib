import Langlands.Stabilization.Ordinary.Local.GeometricRegularTransport
import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.BaseChange

/-! # Transporting full centralizers after scalar extension -/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Geometric.Descent
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

variable {K : Type u} [Field K] [CharZero K]

private theorem conjugate_image (M G : Component K) (j : M.G ⟶ G.G) (x y : M.points)
    (h : geometricConjugate (Iso.refl M.G) x y) :
    let b := toAlgebraicClosure K
    let B := baseChangeSectionHom b G.G
    let H := (GroupScheme.baseChange b).obj G.G
    ∃ e : H ≅ H, B (rationalPoints.map j x) ≫ e.hom.hom.hom = B (rationalPoints.map j y) := by
  intro b B H
  let A := baseChangeSectionHom b M.G
  obtain ⟨w, hw⟩ := h
  change w⁻¹ * A x * (rationalPoints.map ((GroupScheme.baseChange b).map (𝟙 M.G)) w) = A y at hw
  simp only [(GroupScheme.baseChange b).map_id, rationalPoints.map_apply,
    Grp.id_hom_hom, Category.comp_id] at hw
  let f := rationalPoints.map ((GroupScheme.baseChange b).map j)
  have nat (z : M.points) : B (rationalPoints.map j z) = f (A z) :=
    baseChangeSectionHom_naturality b j z
  refine ⟨H.innerIso (f w)⁻¹, ?_⟩
  have hconst (z : rationalPoints H) : H.constantPoint z (Over.mk (𝟙 _)) = z := by
    change (𝟙 _ ≫ z) = z
    exact Category.id_comp _
  rw [comp_innerIso_hom, hconst, inv_inv, nat, nat, ← hw, map_mul, map_mul, map_inv]

private theorem centralizer_extension (G : Component K) (x : G.points) :
    let b := toAlgebraicClosure K
    (((GroupScheme.baseChange b).obj G.G).pointCentralizer
      (baseChangeSectionHom b G.G x)).IsRepresentedBy
        ((GroupScheme.baseChange b).map (fullCentralizer G.reductive x).hom) := by
  intro b
  have h := (fullCentralizer G.reductive x).represents.baseChange b
  rw [pointCentralizer_baseChange] at h
  exact h

private theorem map_semisimple (M G : Component K) (j : M.G ⟶ G.G) (x : M.points)
    (hx : M.Semisimple x) : G.Semisimple (rationalPoints.map j x) := by
  intro n ρ
  rw [rationalPoints.map_apply, ← MatrixRepresentation.rationalMatrix_restrict ρ j x]
  exact hx n (ρ.restrict j)

theorem geometricRegularTransport : GeometricRegularTransportStatement.{u} := by
  intro K _ _ M G j x y hx hy h
  obtain ⟨e, he⟩ := conjugate_image M G j x y h
  have hr := isRepresentedBy_pointCentralizer_comp_iso
    (centralizer_extension G (rationalPoints.map j x)) e
  rw [he] at hr
  let a := hr.isoOfIsRepresentedBy (centralizer_extension G (rationalPoints.map j y))
  constructor
  · intro hreg
    exact ⟨map_semisimple M G j y hy, IsTorus.of_baseChange (K := AlgebraicClosure K)
      (IsTorus.of_iso a.symm (hreg.2.baseChange (K := AlgebraicClosure K)))⟩
  · intro hreg
    exact ⟨map_semisimple M G j x hx, IsTorus.of_baseChange (K := AlgebraicClosure K)
      (IsTorus.of_iso a (hreg.2.baseChange (K := AlgebraicClosure K)))⟩

end Langlands.Stabilization.Ordinary.Local
