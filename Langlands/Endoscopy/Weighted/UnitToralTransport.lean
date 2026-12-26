import Langlands.Endoscopy.Weighted.UnitRadical
import Langlands.Endoscopy.Weighted.LocalFaceCell
import Langlands.Endoscopy.Weighted.RadicalNormalizationReduction
import Langlands.Endoscopy.Weighted.LeviIwasawaProof
import Langlands.GroupScheme.Lie.ElementCentralizerTangent

/-! # Integral diagonalization along a toral direction of unit discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie
open _root_.CategoryTheory _root_.AlgebraicGeometry MulAction GroupScheme
open LeviDescentActual LeviLatticeActual LeviIwasawaProof
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (M : IntegralModel ↥𝒪[F] F G)
  (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)

/-- An integral direction whose generic centralizer is the maximal torus
centralizing the vector, with unit discriminant and reductive reduction. -/
structure UnitToralDirection (z : Space G) : Prop where
  group : IsConnectedReductive G
  special : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)
  toral : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
    IsMaximalTorus j ∧ (Lie.elementCentralizer G z.toMul).IsRepresentedBy j
  centralizer : Dynamic.centralizer (M.genericCocharacter χ) = Lie.elementCentralizer G z.toMul
  unit : lieDiscriminantFactor F z = 1

attribute [local instance] affine_cell
variable {M χ}

open GroupScheme.Lie in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ToralCell.ad_eq_zero {x : Space (M.cellLevi χ)}
    (hc : Dynamic.centralizer (M.genericCocharacter χ) =
      elementCentralizer G (leviLie M χ x).toMul) :
    LieAlgebra.ad F (Space (M.cellLevi χ)) x = 0 := by
  apply LinearMap.ext
  intro y
  let X := leviLie M χ x
  let Y := leviLie M χ y
  have h : Y ∈ elementCentralizerLie G X.toMul := by
    rw [elementCentralizerLie, ← hc, SubgroupFunctor.lie_eq_range _ _ _
      (M.isRepresentedBy_cellLeviHom χ)]
    exact LinearMap.mem_range_self _ y
  let c := finiteCoordinates G
  let e := c.equiv (.of (CommRingCat.of F) F)
  have hd := (mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul Y.toMul).mp h
  have hb : adjointDifferentialFamily c X (e Y) = e ⁅X, Y⁆ :=
    adjointDifferentialLieHom_apply_bracket c X Y
  have hm : Mono (M.cellLeviHom χ).hom.hom := (M.isRepresentedBy_cellLeviHom χ).1
  apply targetMapLinear_injective (M.cellLeviHom χ) F
  change leviLie M χ ⁅x, y⁆ = leviLie M χ 0
  rw [LieHom.map_lie, map_zero]
  apply e.injective
  rw [← hb, map_zero]
  exact hd

/-- When the cocharacter and the Levi vector have the same centralizer,
the unit discriminant forces integral diagonalization. -/
theorem ToralCell.exists_integral_diagonalizer {x : Space (M.cellLevi χ)} (A : ToralCell M χ x)
    (hc : Dynamic.centralizer (M.genericCocharacter χ) =
      Lie.elementCentralizer G (leviLie M χ x).toMul)
    (hr : lieDiscriminantFactor F (leviLie M χ x) = 1)
    {y : Space G} (hy : y ∈ lattice M) (g : rationalPoints G) (hg : g • y = leviLie M χ x) :
    ∃ k ∈ M.integralPoints, k • y = leviLie M χ x := by
  have hd : lieDiscriminant F x = 1 := by
    change detModuloKernel (LieAlgebra.ad F _ x) = 1
    rw [ad_eq_zero hc, Unramified.RadicalNormalization.detModuloKernel_zero]
  have hr' : lieDiscriminantFactor F x / lieDiscriminantFactor F (leviLie M χ x) ≤ 1 := by
    simp [hr, show lieDiscriminantFactor F x = 1 by simp [lieDiscriminantFactor, hd]]
  obtain ⟨l, t, ht, k, hk, rfl⟩ := levi_unipotent_integral_factor M χ A.group A.special g
  have ht' : t ∈ M.integralPoints := A.integral_of_factor hr' l ⟨t, ht⟩ hk (by
    rw [← hg, inv_smul_smul]
    exact hy)
  have hl : rationalPoints.map (M.cellLeviHom χ) l ∈
      stabilizer (rationalPoints G) (leviLie M χ x) := by
    rw [stabilizer_eq_elementCentralizer, ← hc]
    exact cellLeviHom_mem_centralizer M χ l
  refine ⟨t * k, M.integralPoints.mul_mem ht' hk, ?_⟩
  rw [mul_assoc, mul_smul, ← mem_stabilizer_iff.mp hl] at hg
  exact MulAction.injective _ hg

/-- Any integral point of the rational orbit can be taken to the toral
vector by an integral conjugator, even if the initial diagonalizer has poles. -/
theorem UnitToralDirection.exists_integral_diagonalizer {z y : Space G}
    (A : UnitToralDirection M χ z) (hy : y ∈ lattice M) (g : rationalPoints G) (hg : g • y = z) :
    ∃ k ∈ M.integralPoints, k • y = z := by
  have hz : z ∈ LinearMap.range (Lie.targetMapLinear (M.cellLeviHom χ) F) := by
    rw [← SubgroupFunctor.lie_eq_range _ _ _ (M.isRepresentedBy_cellLeviHom χ), A.centralizer]
    exact Lie.mem_elementCentralizerLie_self z.toMul
  obtain ⟨x, rfl⟩ := hz
  have H : ToralCell M χ x := ⟨A.group, A.special, A.toral⟩
  exact H.exists_integral_diagonalizer A.centralizer A.unit hy g hg

end Langlands.Endoscopy.Weighted.RationalLie
