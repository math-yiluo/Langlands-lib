import Langlands.GroupScheme.Loop.CosetComparisonProof
import Langlands.GroupScheme.Loop.SpringerCriterionProof
import Langlands.GroupScheme.Loop.SpringerPicardAction

/-! # Reading an integral full-level test as an affine Springer fibre -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Langlands.Endoscopy.Weighted
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {k : CommRingCat.{u}} {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
  {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {T : Type v} [Group T] {U : Subgroup T} {keep : T ⧸ U → Prop}
  {D : SpringerDatum G}
local notation "A₀" => CommAlgCat.of k K

/-- A loop identification before passage to cosets, carrying the level to the
positive loops and the test to extension of the inverse translate. -/
structure IntegralLoopChart (K : Type u) [Field K] [Algebra k K]
    (D : SpringerDatum (k := k) G) (U : Subgroup T) (keep : T ⧸ U → Prop) where
  toLoops : T ≃* (loop G).obj (CommAlgCat.of k K)
  level : ∀ g, toLoops g ∈ integral G (CommAlgCat.of k K) ↔ g ∈ U
  test : ∀ g, keep (QuotientGroup.mk g) ↔ D.IntegralOrbit (toLoops g)

namespace IntegralLoopChart
variable (B : IntegralLoopChart K D U keep) [Smooth G.X.hom] [IsAffineHom G.X.hom]

/-- The comparison on all full-level cosets. -/
def grassmannianEquiv : (T ⧸ U) ≃ Grassmannian G A₀ := by
  have h (g h : T) : QuotientGroup.leftRel U g h ↔
      QuotientGroup.leftRel (integral G A₀) (B.toLoops g) (B.toLoops h) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul, B.level]
  exact (Quotient.congr B.toLoops.toEquiv h).trans
    (Equiv.ofBijective _ (fieldCosetComparison G K (Or.inl inferInstance)))

theorem grassmannianEquiv_mk (g : T) :
    B.grassmannianEquiv (QuotientGroup.mk g) = ofCoset G A₀ (QuotientGroup.mk (B.toLoops g)) := rfl

/-- Retaining the geometric integral locus gives exactly the Springer fibre. -/
def springerEquiv : {x // keep x} ≃ D.fibre.toFunctor.obj A₀ :=
  B.grassmannianEquiv.subtypeEquiv (q := fun z => z ∈ D.fibre.obj A₀) (by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ g => exact (B.test g).trans (SpringerDatum.loopCriterion D (B.toLoops g)).symm)

theorem springerEquiv_val (x : {x // keep x}) :
    (B.springerEquiv x).val = B.grassmannianEquiv x.val := rfl

theorem springerEquiv_unit (x : {x // keep x}) :
    (B.springerEquiv x).val = Picard.unit G A₀ ↔ x.val = QuotientGroup.mk 1 := by
  have hu : B.grassmannianEquiv (QuotientGroup.mk 1) = Picard.unit G A₀ := by
    rw [B.grassmannianEquiv_mk, map_one]
    rfl
  rw [B.springerEquiv_val, ← hu, B.grassmannianEquiv.injective.eq_iff]

variable {J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {C : Over (Spec (CommRingCat.of (PowerSeries k)))} {χ : D.V ⟶ C}
  (F : D.CentralizerFamily J χ) [IsSeparated C.hom] [IsCommMonObj J.X]
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  [IsSeparated D.V.hom]

/-- A centralizer loop whose evaluation agrees with a given translation acts on
the Springer fibre by that translation. -/
theorem springerEquiv_translate (a : T) (j : (loop J).obj A₀)
    (ha : B.toLoops a = F.referenceLoop A₀ j) (x y : {x // keep x})
    (hy : y.val = a • x.val) :
    B.springerEquiv y = (F.action Set.univ A₀).smul
      (ofCoset J A₀ (QuotientGroup.mk j)) (B.springerEquiv x) := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective x.val
  have hz := (B.springerEquiv_val x).trans ((congrArg B.grassmannianEquiv hg.symm).trans
    (B.grassmannianEquiv_mk g))
  apply Subtype.ext
  refine Eq.trans ?_ (F.functorAction_coset Set.univ j (B.toLoops g) (B.springerEquiv x) hz).symm
  rw [B.springerEquiv_val, hy, ← hg]
  change B.grassmannianEquiv (QuotientGroup.mk (a * g)) = _
  rw [B.grassmannianEquiv_mk, map_mul, ha]

end IntegralLoopChart
end Langlands.Endoscopy.Weighted
