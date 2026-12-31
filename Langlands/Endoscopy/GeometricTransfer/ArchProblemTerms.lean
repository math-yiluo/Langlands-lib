import Langlands.Endoscopy.GeometricTransfer.ArchProblemRestriction
import Langlands.Endoscopy.GeometricTransfer.ArchParabolicContinuity
import Langlands.GroupScheme.Dynamic.RepresentedStructure

/-! # The two constant terms of a smooth transfer problem -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {X M : SmoothGroup F} {Y Z : SmoothTarget F}
  {U : Problem X Y} {V : Problem M Z}

variable (C : Transfer.Archimedean.Restriction U V)

/-- Realize the source chart by the algebraic Levi embedding in these coordinates. -/
structure SourceChart where
  L : LeviEmbedding X.α M.α
  points : ∀ m, C.P.i m = rationalPoints.map L.i m
  origin : ∀ m, C.P.j m = L.point m

/-- Extract the auxiliary term using the smooth chart and the prescribed central character. -/
def targetTerm (par : Transfer.Archimedean.ParabolicStatement.{u})
    (auxiliary : AuxiliaryParabolicStatement.{u}) : AuxTerm C.Q Y.S Z.S Y.J.V Z.J.V :=
  AuxTerm.ofSmooth auxiliary orbitalIntegrals par C.central C.smoothQ.1 C.smoothQ.2

/-- The algebraic norm inclusions already suffice for equality of the two scalars. -/
theorem twistDet_of_alignment (U : Problem X Y) (V : Problem M Z)
    {L : MW.LeviNorm.Inclusion X.α M.α} {R : MW.LeviNorm.Inclusion Y.θ Z.θ}
    (hi : IsClosedSubgroup L.i)
    (align : MW.LeviNorm.Aligned L R V.N.chart U.N.chart) : twistDet U.N = twistDet V.N := by
  have he : U.N.det = V.N.det := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [U.N.descends, V.N.descends]
    exact LeviMatching.twistDet_of_aligned hi align
  unfold twistDet
  rw [he]

namespace SourceChart
variable {C} (S : SourceChart C) (D : Data U) (B : Data V)
  (par : Transfer.Archimedean.ParabolicStatement.{u})

def chart : ArchLevi X.α M.α := ⟨S.L, C.P, S.points, S.origin⟩

/-- The inclusion and origin of the source chart in the algebraic norm diagram. -/
def inclusion : MW.LeviNorm.Inclusion X.α M.α := ⟨S.L.i, S.L.z, S.L.square⟩

theorem closed : IsClosedSubgroup S.inclusion.i :=
  Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ S.L.defines

theorem compatible : S.chart.Compatible U.D V.D := ⟨C.source, C.character, C.radical⟩

/-- The locus on which the measures and Jacobian compare for the source chart. -/
def regular : Set (Regular M.α) := {p | ∃ q, S.chart.Common U.D V.D q p}

/-- The continuous test integral before passing to the invariant quotients. -/
def raw (par : Transfer.Archimedean.ParabolicStatement.{u}) :
    D.source.tests.Test →L[ℂ] B.source.tests.Test :=
  S.chart.sourceTerm X.V M.V par.1 C.smoothP U.D

theorem raw_apply (f : X.tests) :
    (show M.tests from S.raw D B par f).val = C.P.constant U.D.ω f.val := rfl

variable (hd : Dense S.regular)
  (hz : ∀ g : M.tests, IsClosed {p : Regular M.α | sourceOrbital V.D p g = 0})

include hd hz in
/-- Closed zero sets suffice here. No choice of continuously varying centralizer
measures is needed in the kernel argument. -/
theorem kernel : D.source.tests.kernel ≤ B.source.tests.kernel.comap (S.raw D B par).toLinearMap := by
  intro f hf
  let g : M.tests := S.raw D B par f
  have he : S.regular ⊆ {p : Regular M.α | sourceOrbital V.D p g = 0} := by
    rintro p ⟨q, h⟩
    have e := (h.evaluation D.neutral B.neutral S.compatible par.2 (converges U) (converges V)
      f g (S.raw_apply D B par f)).trans (show source U.D D.neutral X.V (converges U) q f = 0
        from (Submodule.mem_iInf _).mp hf q)
    have hn : (targetRoot p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (pow_pos (norm_pos_iff.mpr (p.property.some.semisimple.movingDet_ne_zero
        V.D.reductive V.D.finiteOrder)) _)).ne'
    rw [source_apply] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hn (index_ne_zero V.D B.neutral p))
  apply (Submodule.mem_iInf _).mpr
  intro p
  have e : sourceOrbital V.D p g = 0 := closure_minimal he (hz g) (hd p)
  change source V.D B.neutral M.V (converges V) p g = 0
  rw [source_apply, e, mul_zero]

/-- Source restriction on the invariant quotients in fixed Haar coordinates. -/
def restrict (hd : Dense S.regular)
    (hz : ∀ g : M.tests, IsClosed {p : Regular M.α | sourceOrbital V.D p g = 0}) :
    D.source.Q →L[ℂ] B.source.Q :=
  D.source.tests.kernel.liftQL (B.source.proj.comp (S.raw D B par))
    (fun _ hf => (Submodule.Quotient.mk_eq_zero _).mpr (S.kernel D B par hd hz hf))

theorem restrict_proj (f : X.tests) :
    S.restrict D B par hd hz (D.source.proj f) = B.source.proj (S.raw D B par f) := rfl

theorem restrict_eval {p : Regular M.α} {q : Regular X.α} (h : S.chart.Common U.D V.D q p)
    (f : D.source.Q) :
    B.source.tests.eval p (S.restrict D B par hd hz f) = D.source.tests.eval q f := by
  obtain ⟨f, rfl⟩ := D.source.proj_surjective f
  exact h.evaluation D.neutral B.neutral S.compatible par.2 (converges U) (converges V) f
    (S.raw D B par f) (S.raw_apply D B par f)

variable (auxiliary : AuxiliaryParabolicStatement.{u}) (hc : C.Compatible) (ht : Dense C.common)

/-- For aligned norm charts the two constant term operators commute with transfer. -/
theorem commute {R : MW.LeviNorm.Inclusion Y.θ Z.θ}
    (align : MW.LeviNorm.Aligned S.inclusion R V.N.chart U.N.chart) :
    (RowComparison.restrict C hc ht (targetTerm C par auxiliary) B).comp D.transfer =
      B.transfer.comp (S.restrict D B par hd hz) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := D.source.proj_surjective x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, S.restrict_proj,
    RowComparison.transfer_constant C hc ht (targetTerm C par auxiliary) D B par.2 f
      (S.raw D B par f) (S.raw_apply D B par f),
    twistDet_of_alignment U V S.closed align, div_self (twistDet_ne_zero V.N), one_smul]

/-- Induction of a transferred continuous form is transfer of the induced form. -/
theorem transpose {R : MW.LeviNorm.Inclusion Y.θ Z.θ}
    (align : MW.LeviNorm.Aligned S.inclusion R V.N.chart U.N.chart)
    (d : (Data.target V).Q →L[ℂ] ℂ) :
    (d.comp B.transfer).comp (S.restrict D B par hd hz) =
      (d.comp (RowComparison.restrict C hc ht (targetTerm C par auxiliary) B)).comp D.transfer := by
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    S.commute D B par hd hz auxiliary hc ht align]

end SourceChart
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.SmoothProblem
