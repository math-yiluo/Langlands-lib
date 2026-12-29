import Langlands.Endoscopy.Weighted.FacetInclusionCentralizer
import Langlands.Endoscopy.Weighted.FacetGradeRestriction
import Langlands.Endoscopy.Weighted.FacetOriginModel

/-! # The toral action of the pointwise stabilizer of embedded grades -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- A sufficient torus assertion for the centralizer comparison. An element of
an enclosing full fixer acting trivially on the embedded grades has the same
permutations on all enclosing grades as a single rational point of the chart
torus in that fixer. -/
def InclusionTorusActionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U : Y.At Z} {U₀ : Y₀.At Z₀}
      (i : U.Inclusion U₀) (y : U₀.compact.K),
    (∀ (d' : ℚ) (z : t.grade v d'),
      U₀.action d' y (i.transport.gradeEmbedding v d' z) = i.transport.gradeEmbedding v d' z) →
    ∃ b : U₀.compact.K, (∃ h, geometricPoint Y₀.C.G b.val = Y₀.C.point h) ∧
      U₀.gradePerm b = U₀.gradePerm y

variable {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ} {d : ℚ}

/-- The full character lattice is common to both charts. Consequently extension
by zero reaches every purely toral vector in an enclosing grade. -/
theorem Transport.Restricts.toral_mem_range {h : R ⊆ R₀} (s : t₀.Restricts t h)
    (z : t₀.grade v d) (hz : z.val.2 = 0) : z ∈ Set.range (s.gradeEmbedding v d) := by
  change z ∈ (s.includeGrade v d).range
  exact (s.mem_range_iff v d z).mpr (fun a _ => congrFun hz a)

namespace Inherited.At.Inclusion

variable [Finite k] {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v}
  {U : Y.At Z} {U₀ : Y₀.At Z₀} (i : U.Inclusion U₀)

/-- The hypothesis on the smaller grades gives pointwise fixation of every
purely toral vector at every depth in the enclosing chart. -/
theorem fixes_toralGrade (y : U₀.compact.K)
    (hy : ∀ (d : ℚ) (z : t.grade v d),
      U₀.action d y (i.transport.gradeEmbedding v d z) = i.transport.gradeEmbedding v d z)
    (z : t₀.grade v d) (hz : z.val.2 = 0) : U₀.action d y z = z := by
  obtain ⟨w, rfl⟩ := i.transport.toral_mem_range z hz
  exact hy d w

end Inherited.At.Inclusion

end Langlands.Endoscopy.Weighted.Facet
