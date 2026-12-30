import Langlands.Ngo.Nonstandard.PairedDefectChart
import Langlands.Ngo.Nonstandard.FlatCapCover
import Langlands.Ngo.Nonstandard.PointedChartShrink

/-! # Pointwise defect bounds in the transverse comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z v' w' z' g c g' c'
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry Counting

attribute [local instance 30000] adicDerived
attribute [local instance] FlatNeighborhood.lft FlatNeighborhood.qc FlatNeighborhood.flat

namespace CameralChartData
attribute [local instance] finiteI characters cocharacters group

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 X.hom]
    (H : CameralChartData.{u,v,w,z} X) (H' : CameralChartData.{u,v',w',z'} X)

/-- The two marks and their domains may vary with the point of the comparison base.
Only the chosen lifts of the points are tested against the defect bounds. -/
def HasPointwiseData (b b' : ℕ) (D : LineBundle X.left)
    {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ ℓ)]
    (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (C F : Db ℓ Z.left) : Prop :=
  ∃ (_ : IrreducibleSpace Z.left) (U : Scheme.{u}) (j : U ⟶ Z.left)
    (_imm : IsOpenImmersion j) (_irr : IrreducibleSpace U) (_aff : IsAffine U)
    (d : ℕ) (_sm : SmoothOfRelativeDimension d (j ≫ Z.hom))
    (E : Type u) (_ : Field E) (_ : IsFiniteOrGeometric E) (_ : ringChar E ≠ ℓ)
    (lc : LisseCohomology ℓ ((pull ℓ j).obj C)) (lf : LisseCohomology ℓ ((pull ℓ j).obj F)),
    (letI : Smooth (j ≫ Z.hom) := SmoothOfRelativeDimension.smooth d _
     letI : QuasiCompact (j ≫ Z.hom) :=
       HasAffineProperty.iff_of_isAffine.mpr (inferInstanceAs (CompactSpace U))
     ∀ y, TransverseAt (j ≫ Z.hom) y (smoothMonodromy (j ≫ Z.hom) ℓ)
       (ordinaryLisse _ lc) (ordinaryLisse _ lf)) ∧
    ∀ x : Z.left, ∃ (N : FlatNeighborhood ℓ E x) (m : H.Marked D) (m' : H'.Marked D)
        (r : N.Y ⟶ m.Q.toScheme) (r' : N.Y ⟶ m'.Q.toScheme),
      m.defect (r N.y) ≤ b ∧ m'.defect (r' N.y) ≤ b' ∧
      m.Realizes.{u,v,w,z,g,c} r (fun i => (restrictHeart ℓ N.p N.hp).obj (perverseGrading Z.hom C i)) ∧
      m'.Realizes.{u,v',w',z',g',c'} r' (fun i => (restrictHeart ℓ N.p N.hp).obj (perverseGrading Z.hom F i))

variable [Finite k] [IsProper X.hom] [GeometricallyConnected X.hom] (hx : StacksIsProjective X.hom)
include hx

/-- One degree threshold works for all comparison bases and all pointwise choices. -/
theorem pointwiseThreshold (b b' : ℕ) :
    ∃ n : ℕ, ∀ D : LineBundle X.left, Nonempty (Curve.SquareRoot X D) →
      (n : ℤ) < Curve.degree X D → ∀ {ℓ : ℕ} [Fact ℓ.Prime]
      {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ ℓ)]
      (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
      (C F : Db ℓ Z.left),
      HasPointwiseData.{u,v,w,z,v',w',z',g,c,g',c'} H H' b b' D Z C F →
      HasTransverseCapCharts.{u,u,u} Z C F := by
  obtain ⟨n, hn⟩ := pairedThreshold.{u,v,w,z,v',w',z',g,c,g',c'} H hx H' b b'
  refine ⟨n, ?_⟩
  intro D hD hd ℓ _ K _ _ _ Z _ _ _ C F data
  obtain ⟨_, U, j, _, _, _, d, _, E, _, base, different, lc, lf, transverse, test⟩ := data
  apply HasTransverseCapCharts.of_flat j d lc lf transverse base different
  intro x
  obtain ⟨N, m, m', r, r', left, right, l, t⟩ := test x
  obtain ⟨h, h', both⟩ := hn D hD hd m m'
  let O := commonDefectOpen r r' h h' b b'
  have hy : N.y ∈ O := ⟨left, right⟩
  have : IsLocallyNoetherian N.Y := LocallyOfFiniteType.isLocallyNoetherian N.a
  have : CompactSpace N.Y := QuasiCompact.compactSpace_of_compactSpace N.a
  have : IsNoetherian N.Y := ⟨⟩
  have : TopologicalSpace.NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact O.ι := ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  obtain ⟨ha, _⟩ := openIntermediate E base ℓ different N.Y O.toScheme N.a O.ι
  refine ⟨{ Y := O.toScheme, a := O.ι ≫ N.a, p := O.ι ≫ N.p, hp := chartPreservesComp ha N.hp,
            y := ⟨N.y, hy⟩, above := N.above }, ?_⟩
  refine both N.Y r r' O.toScheme O.ι O.range_ι.subset ℓ _ _ ?_ ?_
  · exact HasPointedPicardData.shrink l ha (fun i => chartRestrictComp ha N.hp (perverseGrading Z.hom C i))
  · exact HasPointedPicardData.shrink t ha (fun i => chartRestrictComp ha N.hp (perverseGrading Z.hom F i))

/-- Arithmetic comparison in every degree on the comparison base. -/
theorem comparisonThreshold (b b' : ℕ)
    (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u}) (strict : StrictLocalCapStatement.{u})
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u}) (avg : CharacterAverageStatement.{u,u})
    (symm : CharacterSymmetryStatement.{u,u}) (supp : StableSupportMeetingStatement.{u,u}) :
    ∃ n : ℕ, ∀ D : LineBundle X.left, Nonempty (Curve.SquareRoot X D) →
      (n : ℤ) < Curve.degree X D → ∀ {ℓ : ℕ} [Fact ℓ.Prime]
      {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ ℓ)]
      (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
      (C F : Db ℓ Z.left),
      HasPointwiseData.{u,v,w,z,v',w',z',g,c,g',c'} H H' b b' D Z C F →
      GradedComparison (perverseGrading Z.hom C) (perverseGrading Z.hom F) := by
  obtain ⟨n, hn⟩ := pointwiseThreshold.{u,v,w,z,v',w',z',g,c,g',c'} H H' hx b b'
  refine ⟨n, ?_⟩
  intro D hD hd ℓ _ K _ _ _ Z _ _ _ C F data
  exact (hn D hD hd Z C F data).comparison ceiling split geom strict cap filtration prod avg symm supp

end CameralChartData
end Langlands.Ngo.Nonstandard
