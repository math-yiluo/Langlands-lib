import Langlands.Endoscopy.Weighted.ToralStability
import Langlands.Endoscopy.Weighted.ToralChartVector
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus

/-! # Nearby rational representatives in a fixed centralizer torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard toralCoordinate PrimeDescent
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel GroupScheme.Lie.FieldLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] {D : BasedDatum}
local notation "Ω" => SeparableClosure F
local notation "CB" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

namespace toralCoordinate
variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]

open GroupScheme.Lie in
theorem lie_eq_zero (X Y : Additive (lieKernel T.toGrp Ω)) : ⁅X,Y⁆ = 0 := by
  refine lie_eq_zero_of_scalarExtension T.toGrp Ω ?_ X Y
  intro x y
  let c := finiteCoordinates T.toGrp
  let e := c.equiv (.of (CommRingCat.of F) F)
  have h : y ∈ elementCentralizerLie T.toGrp x.toMul := by
    apply (mem_elementCentralizer T.toGrp).mpr
    intro A _ _ a
    exact (commute_iff_eq _ _).mpr (mul_comm _ _)
  have hd := (mem_elementCentralizerLie_iff_adjointDifferential_self c x.toMul y.toMul).mp h
  have hb : adjointDifferentialFamily c x (e y) = e ⁅x,y⁆ :=
    adjointDifferentialLieHom_apply_bracket c x y
  apply e.injective
  rw [← hb, map_zero]
  exact hd

theorem chartVector_commute {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    (i : T.toGrp ⟶ M) (hs : IsSplitTorus ((CB).obj T).toGrp)
    (e : D.X ≃ₗ[ℤ] geometricCharacters T) (X Z : ToralPoint D Ω) :
    ⁅chartVector i hs e X,chartVector i hs e Z⁆ = 0 := by
  rw [chartVector, LinearMap.comp_apply, LinearMap.comp_apply, ← Lie.targetMapLinear_lie,
    lie_eq_zero, map_zero]

end toralCoordinate

namespace LocalLevi
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {x : RationalLie.Space C.M} {X : ToralPoint D (SeparableClosure F)}
    {m : Points (SeparableClosure F) C.M}

/-- The finite-stage representative becomes the prescribed toral vector
after conjugation by the original geometric diagonalizer. -/
def RealizesDiagonal (C : LocalLevi π ρ S) (P : UnramifiedStage F)
    [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]
    (m : Points Ω C.M) (Y : ToralPoint D (SeparableClosure P.K))
    (y : Additive (lieKernel C.M P.K)) : Prop :=
  ∃ z : Additive (lieKernel C.M Ω), P.RealizesVector y z ∧
    adjoint C.M Ω m z = C.diagonalVector (pullValues P.closureEquiv Y)

theorem Diagonalizes.nearby (hm : C.Diagonalizes x X m) (hreg : ToralRegular X) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (e : D.X ≃ₗ[ℤ] geometricCharacters T),
      ToralChart S ρ π.proj X e ∧
      ∃ N : ℕ, ∀ (P : UnramifiedStage F) [Algebra F (SeparableClosure P.K)]
        [IsScalarTower F P.K (SeparableClosure P.K)]
        [Algebra ↥𝒪[F] ↥𝒪[P.K]] [Algebra ↥𝒪[F] P.K]
        [IsScalarTower ↥𝒪[F] ↥𝒪[P.K] P.K] [IsScalarTower ↥𝒪[F] F P.K],
        ∀ Y : ToralPoint D (SeparableClosure P.K),
          (∀ τ : Gal(SeparableClosure P.K/P.K), ∀ χ,
            Y (latticeAction e (scalarRestriction P.closureEquiv τ) χ) = τ (Y χ)) →
          ToralJet F N (pullValues P.closureEquiv Y - X) →
          ∃ y : Additive (lieKernel C.M P.K), C.RealizesDiagonal P m Y y ∧
            P.SameIntegralLocus C.B (Lie.targetMapLinear C.i F x) (Lie.targetMapLinear C.i P.K y) := by
  obtain ⟨T, i, hi, -, d, hd, he⟩ := hm.chart hreg
  have : IsAffineHom T.toGrp.X.hom := hi.2.1.isAffineHom
  have := hi.1.smooth
  have : LocallyOfFiniteType T.toGrp.X.hom := inferInstance
  have := C.redG.connectedSpace
  have hs : IsSplitTorus ((CB).obj T).toGrp :=
    IsSplitTorus.of_iso (CommGroupScheme.groupIso d) C.P.isSplitTorus
  let e := C.L.weight.trans (chartPullback d)
  let f := (Lie.targetMapLinear C.i Ω).comp (chartVector i hs e)
  have hX : f X = lieKernelMapLinear C.G (Algebra.ofId F Ω) (Lie.targetMapLinear C.i F x) := by
    rw [lieKernelMapLinear_targetMapLinear]
    exact congrArg (Lie.targetMapLinear C.i Ω) (hm.chartVector_eq hd hs)
  have hc (Z) : ⁅f X,f Z⁆ = 0 := by
    dsimp only [f, LinearMap.comp_apply]
    rw [← Lie.targetMapLinear_lie, chartVector_commute, map_zero]
  obtain ⟨N, hN⟩ := LocalModel.toral_stability C.B C.smooth _ (hm.ambient hreg) f X hX hc
  refine ⟨T, e, he, N, ?_⟩
  intro P _ _ _ _ _ _ Y hY hjet
  obtain ⟨y, hy⟩ := descend P.closureEquiv i hs e Y hY
  have hy' : P.RealizesVector y (chartVector i hs e (pullValues P.closureEquiv Y)) := hy
  refine ⟨y, ⟨_, hy', ?_⟩, hN P _ hjet _ (hy'.target C.i)⟩
  exact hd.adjoint_chartVector hs C.P.isSplitTorus C.L.weight _

end LocalLevi
end Langlands.Endoscopy.Weighted
