import Langlands.Endoscopy.SimultaneousTransfer.CuspidalSupport
import Langlands.Endoscopy.SimultaneousTransfer.FiniteBlock

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F)

abbrev RowIndex := Σ e, (Z.main e).N.rows (Z.Y (Z.top e)).E

abbrev fiber (j : Z.RowIndex) := (Z.main j.1).N.locus (Z.Y (Z.top j.1)).E j.2.val

abbrev representatives (j : Z.RowIndex) := NormData.consistent ((Z.main j.1).reps j.2)

def factor (j : Z.RowIndex) (i : Regular Z.X.α) :=
  (Z.main j.1).N.extend (Z.Y (Z.top j.1)).E (Z.main j.1).A.Δ j.2.val i.val

/-- A finite set of regular rows on a common rational matching locus.
The ratio condition concerns only the transfer factors on representatives. -/
structure RegularBlock where
  base : Z.RowIndex
  chosen : Finset Z.RowIndex
  mem : base ∈ chosen
  same : ∀ j ∈ chosen, Z.fiber j = Z.fiber base
  size : (Z.representatives base).reps.card = chosen.card
  separate : ∀ i k : ↥(Z.representatives base).reps, i ≠ k →
    ∃ (σ : Equiv.Perm ↥chosen) (a : ℂ), a ≠ 1 ∧ ∀ j : ↥chosen,
      (Z.factor (σ j).val i.val)⁻¹ * Z.factor (σ j).val k.val =
        a * ((Z.factor j.val i.val)⁻¹ * Z.factor j.val k.val)

namespace RegularBlock
variable {Z} (B : Z.RegularBlock)

theorem common (j : ↥B.chosen) : (Z.representatives j.val).reps = (Z.representatives B.base).reps :=
  NormData.consistent_eq _ _ (B.same j.val j.property)

/-- The matrix uses the measured full-to-neutral component indices, the
descended determinant and the normalized transfer factors on the chosen lifts. -/
def matrix : FiniteBlock ↥(Z.representatives B.base).reps ↥B.chosen where
  index i := Z.X.D.index i.val
  pos i := by
    let Q := LeftQuotient ((neutralPoints (Z.X.D.model i.val).i).subgroupOf
        ((rationalTwist Z.X.α).centralizer i.val.val))
    have : Finite Q := (Z.X.D.components i.val).finite
    have : Nonempty Q := ⟨leftQuotientMap _ 1⟩
    exact Nat.card_pos
  root j := (Z.main j.val.1).N.twistRoot
  root_ne j := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    ((LocalField.residueNormalizedAbsoluteValue F).pos (Z.main j.val.1).N.nonzero)).ne'
  delta j i := Z.factor j.val i.val
  nonzero j i := by
    have h : i.val.val ∈ Z.fiber j.val := by
      rw [B.same j.val j.property]
      exact (Z.representatives B.base).classes.mem i
    unfold factor NormData.extend
    rw [dite_eq_left h]
    exact Units.ne_zero _
  size := by simpa using B.size
  separate := B.separate

theorem forward (j : ↥B.chosen) (f : Z.X.tests.Test) :
    (Z.main j.val.1).rows.row j.val.2 f =
      B.matrix.forward (fun i => Z.X.tests.orbital i.val f) j := by
  let o := fun i : Regular Z.X.α => Z.X.tests.orbital i
  change Finsupp.linearCombination ℂ o ((Z.main j.val.1).A.coeff j.val.2.val
    (Z.representatives j.val)) f = _
  simp only [Factors.coeff, map_sum, LinearMap.sum_apply, Finsupp.linearCombination_single,
    LinearMap.smul_apply, smul_eq_mul]
  rw [B.common j, ← Finset.sum_attach]
  rfl

variable [CharZero F] (laws : DescentLaws.{u})

theorem recover (coh : Z.X.D.Coherent) (disc : DiscriminantConjugacyStatement.{u})
    (p : Regular Z.X.α) (hp : p.val ∈ Z.fiber B.base) :
    ∃ c : (Z.diagram laws).Regular (Z.rows laws) →₀ ℂ, ∀ f, Z.X.tests.orbital p f =
      c.sum (fun j a => a * (Z.diagram laws).regularRow (Z.rows laws) j f) := by
  classical
  obtain ⟨i, g, _, hg⟩ := (Z.representatives B.base).classes.covers p.val hp
  let t : ℂ := ((Z.X.D.ω g)⁻¹ : ℂˣ).val
  refine ⟨∑ j : ↥B.chosen, Finsupp.single j.val (t * B.matrix.inverseCoeff i j), ?_⟩
  intro f
  let v : Z.RowIndex → ℂ := fun j => (Z.main j.1).rows.row j.2 f
  let x : ↥(Z.representatives B.base).reps → ℂ := fun k => Z.X.tests.orbital k.val f
  have ev : Z.X.tests.orbital p f = t * x i :=
    Source.eval_conj coh Z.X.d disc orbitalCharacter i.val p g hg (Z.X.tests.classOf f)
  change Z.X.tests.orbital p f = Finsupp.linearCombination ℂ v
    (∑ j : ↥B.chosen, Finsupp.single j.val (t * B.matrix.inverseCoeff i j))
  rw [ev, ← congrFun (B.matrix.left x) i]
  simp only [FiniteBlock.backward, Finset.mul_sum, map_sum, Finsupp.linearCombination_single,
    smul_eq_mul, mul_assoc]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun a => t * (B.matrix.inverseCoeff i j * a))
    (B.forward j f).symm

end RegularBlock

/-- Geometric and numerical inputs for elliptic inversion on this family. -/
def Blocks : Prop := ∀ p ∈ Z.essential, ∃ B : Z.RegularBlock, p.val ∈ Z.fiber B.base

theorem inversion_of_blocks [CharZero F] (laws : DescentLaws.{u}) (coh : Z.X.D.Coherent)
    (disc : DiscriminantConjugacyStatement.{u}) (cover : Z.Blocks) :
    (Z.diagram laws).EllipticInversion (Z.rows laws) := by
  apply Z.inversion laws coh disc
  intro p hp
  obtain ⟨B, h⟩ := cover p hp
  exact B.recover laws coh disc p h

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
