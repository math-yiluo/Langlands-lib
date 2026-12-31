import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliaryTerms
import Langlands.Endoscopy.GeometricTransfer.AuxiliaryDiscriminant
import Langlands.Endoscopy.GeometricTransfer.ArchLevi

/-! # Stable restriction from a smooth auxiliary constant term -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.AuxTerm
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v w
variable {F : Type u} [RCLike F] {H J M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {σ : M ≅ M} {ψ : N ≅ N}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {P : Transfer.Archimedean.AuxiliaryParabolic E B}
  {S : StableData E} {T : StableData B}
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints J)] [ChartedSpace W (rationalPoints N)]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints N)]
  (A : AuxTerm P S T V W) (hi : P.chart.Iwasawa S.dg T.dg)
  (hs : StableConverges S V) (ht : StableConverges T W)
  (R : ∀ q : Regular φ, StableRepresentatives φ q)
  (L : ∀ p : Regular ψ, StableRepresentatives ψ p)

/-- The locus on which the two transversals carry the common-orbit comparison. -/
def commonRows (P : Transfer.Archimedean.AuxiliaryParabolic E B)
    (S : StableData E) (T : StableData B)
    (R : ∀ q : Regular φ, StableRepresentatives φ q)
    (L : ∀ p : Regular ψ, StableRepresentatives ψ p) : Set (Regular ψ) :=
  {p | ∃ q, P.Common S T q p (R q) (L p)}

include hi in
/-- Evaluation of the constant term uses the projected normalizations on both sides. -/
theorem stable_raw (q : Regular φ) (p : Regular ψ) (h : P.Common S T q p (R q) (L p))
    (f : (aux S V).tests) : stable T W ht L p (A.raw f) = stable S V hs R q f :=
  A.evaluation hi hs ht R L q p h (projected_root E q (R q)) (projected_root B p (L p)) f

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  {x : ArchOrbital.Parameter (stableSpace S V hs R) X}
  {y : ArchOrbital.Parameter (stableSpace T W ht L) Y}
  (up : Y → X) (hu : Continuous up)
  (hx : ∀ q p, P.Common S T q p (R q) (L p) → x.index q = up (y.index p))
  (hd : Dense (commonRows P S T R L))
  (hy : Continuous (fun p : Regular ψ => y.index p))
  (he : ∀ g : (aux T W).tests, Continuous (fun p : Regular ψ => stable T W ht L p g))

local instance regularTopology : TopologicalSpace (stableSpace T W ht L).tests.Index :=
  inferInstanceAs (TopologicalSpace (Regular ψ))

/-- Restriction on stable tests with the normalized formula on the common locus. -/
def restriction (hi : P.chart.Iwasawa S.dg T.dg) (hu : Continuous up)
    (hx : ∀ q p, P.Common S T q p (R q) (L p) → x.index q = up (y.index p))
    (hd : Dense (commonRows P S T R L)) (hy : Continuous (fun p : Regular ψ => y.index p))
    (he : ∀ g : (aux T W).tests, Continuous (fun p : Regular ψ => stable T W ht L p g)) :
    ArchOrbital.RawRestriction x y where
  raw := A.raw
  up := up
  continuous_up := hu
  regular := commonRows P S T R L
  dense := hd
  continuous_index := hy
  continuous_eval := he
  formula p hp := by
    obtain ⟨q, hq⟩ := hp
    refine ⟨q, hx q p hq, 1, fun f => ?_⟩
    rw [one_mul]
    exact A.stable_raw hi hs ht R L q p hq f

/-- Use the test topologies of the stable spaces in the type of the map. -/
abbrev rawStable : (stableSpace S V hs R).tests.Test →L[ℂ] (stableSpace T W ht L).tests.Test :=
  A.raw

include hi hd he in
/-- Descent of the stable kernel needs no parameters. -/
theorem kernel : (stableSpace S V hs R).tests.kernel ≤
    (stableSpace T W ht L).tests.kernel.comap (A.rawStable hs ht R L).toLinearMap := by
  intro f hf
  have hz : commonRows P S T R L ⊆ {p | stable T W ht L p (A.raw f) = 0} := by
    rintro p ⟨q, hq⟩
    exact (A.stable_raw hi hs ht R L q p hq f).trans ((Submodule.mem_iInf _).mp hf q)
  exact (Submodule.mem_iInf _).mpr fun p =>
    closure_minimal hz (isClosed_eq (he _) continuous_const) (hd p)

/-- The continuous map on stable orbital quotients, independent of parameters. -/
def descend (hi : P.chart.Iwasawa S.dg T.dg) (hd : Dense (commonRows P S T R L))
    (he : ∀ g : (aux T W).tests, Continuous (fun p : Regular ψ => stable T W ht L p g)) :
    SI S V hs R →L[ℂ] SI T W ht L :=
  (stableSpace S V hs R).tests.kernel.liftQL ((stableSpace T W ht L).proj.comp A.raw)
    (fun _ hf => (Submodule.Quotient.mk_eq_zero _).mpr (A.kernel hi hs ht R L hd he hf))

theorem descend_proj (f : (aux S V).tests) :
    A.descend hs ht R L hi hd he ((stableSpace S V hs R).proj f) =
      (stableSpace T W ht L).proj (A.raw f) := rfl

theorem descend_eval (q : Regular φ) (p : Regular ψ) (h : P.Common S T q p (R q) (L p))
    (f : SI S V hs R) :
    (stableSpace T W ht L).tests.eval p (A.descend hs ht R L hi hd he f) =
      (stableSpace S V hs R).tests.eval q f := by
  obtain ⟨f, rfl⟩ := (stableSpace S V hs R).proj_surjective f
  exact A.stable_raw hi hs ht R L q p h f

theorem restriction_descend :
    (A.restriction hs ht R L up hi hu hx hd hy he).descend = A.descend hs ht R L hi hd he := rfl

/-- Transposition of the stable constant term carries finite parameter support from
the Levi to the ambient group, with evaluation given on raw auxiliary tests. -/
theorem induce_apply {U : Set X} {Z : Set Y} (hU : U.Finite) (hZ : Z.Finite)
    (hm : Set.MapsTo up Z U) (d : (stableSpace T W ht L).supported (y.point ⁻¹' Z))
    (f : (aux S V).tests) :
    ((A.restriction hs ht R L up hi hu hx hd hy he).restriction.induce hU hZ hm d).val
      ((stableSpace S V hs R).proj f) = d.val ((stableSpace T W ht L).proj (A.raw f)) := rfl

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.AuxTerm
