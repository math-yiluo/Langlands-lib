import Langlands.Endoscopy.Weighted.LocalFaceStandard

/-! # Recovering the compact subgroup normalization on each face -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open SimultaneousTransfer _root_.Topology

namespace RationalLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

variable {M : IntegralModel ↥𝒪[F] F G}

theorem compactUnit_orbitAt_iff {z y : Space G} (e : y = z)
    (m : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) z)) :
    CompactUnit (orbitAt e m).dh ↔ CompactUnit m.dh := by
  refine ⟨?_, compactUnit_orbitAt e m⟩
  subst z
  exact fun h => h

namespace CellRow

variable {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
  [IsAffine (M.cellLevi χ).X.left] [IsAffineHom (M.cellLevi χ).X.hom]
  [LocallyOfFiniteType (M.cellLevi χ).X.hom]
  (B : CellRow.{u,v,w,k} M χ)

variable {c : B.C} {n : B.row.Measures} (m : OrbitMeasure (groupHaar M) (B.T c))

/-- Equip the cell stabilizer isomorphism with preservation of the
specified stabilizer measures. -/
def Comparison.stabilizerEquiv (A : B.Comparison c n m.ν) :
    {e : B.S c ≃ₜ* B.T c // MeasurePreserving e (n.dt c) m.dh} :=
  ⟨A.stabilizerIso, A.stabilizerIso.continuous.measurable, A.map_stabilizer m⟩

theorem Comparison.standard_iff (A : B.Comparison c n m.ν) :
    CompactUnit (n.dt c) ↔ CompactUnit m.dh := by
  refine ⟨fun h => ?_, A.compactUnit m⟩
  let e := A.stabilizerEquiv B m
  rw [← e.property.map_eq]
  exact h.map e.val

end CellRow
end RationalLie

namespace CentralizerArrangement.CoverCells.Heights

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {A : CentralizerArrangement.{u,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  (W : Z.Heights) (X₀ : Cv.Representatives.{u,v,w,k})

variable {W X₀} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}
  (N : W.Measures X₀ m)

omit [IsAffineHom M.X.hom] in
/-- The standard normalization is independent of both the face and the
particular comparison measures used to evaluate it. -/
theorem Measures.standard_iff (s : A.faceIndices) :
    (N.row s).Standard ↔ ∀ c, CompactUnit (m c).dh := by
  change (∀ c : X₀.I, CompactUnit ((N.row s).dt c)) ↔ _
  apply forall_congr'
  intro c
  let h := W.image X₀ s c
  have hc : (W.rows X₀ s).Comparison c (N.row s) (orbitAt h (m c)).ν := by
    rw [orbitAt_quotient]
    exact N.comparison s c
  exact (hc.standard_iff _ _).trans (compactUnit_orbitAt_iff h (m c))

end CentralizerArrangement.CoverCells.Heights
end Langlands.Endoscopy.Weighted
