import Langlands.AbelianScheme.SmoothLocusNormalization
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion
import Mathlib.Algebra.Module.Torsion.Basic
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Picard torsion of proper curves and multicross singularities -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The wedge of `r` formal discs as a subalgebra of the product of their rings.
The branch sections have a common value at the origins. -/
def multicrossRing (k : Type u) [Field k] (r : ℕ) :
    Subalgebra k (Fin r → PowerSeries k) where
  carrier := {f | ∀ i j, PowerSeries.constantCoeff (f i) = PowerSeries.constantCoeff (f j)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {f g} hf hg := by
    intro i j
    simp only [Set.mem_ofPred_eq] at hf hg
    simp [hf i j, hg i j]
  mul_mem' {f g} hf hg := by
    intro i j
    simp only [Set.mem_ofPred_eq] at hf hg
    simp [hf i j, hg i j]
  algebraMap_mem' := by
    intro a i j
    rfl

/-- A multicross singularity has a completed local ring equal to a wedge of at least two
formal discs over the base field (Stacks Project, Algebraic Curves, Definition 16.2). -/
def IsMulticrossPoint {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    (y : Y) : Prop :=
  letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p y
  ∃ r : ℕ, 2 ≤ r ∧
    Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
      (Y.presheaf.stalk y) ≃ₐ[k] multicrossRing k r)

/-- For a proper scheme of dimension at most one over a field, the geometric genus is
the sum of the genera of the normalized one-dimensional geometric components.
It is the first structure-sheaf cohomology dimension of the normalization of the
reduced base change to the algebraic closure. -/
def curveGeometricGenus {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    [IsProper p] : ℕ :=
  let L := AlgebraicClosure k
  let t := Spec.algebraMap k L
  let Ybar := pullback p t
  let r := Ybar.nilradical.subschemeι ≫ pullback.snd p t
  letI : IsLocallyNoetherian Ybar.nilradical.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian r
  letI : LocallyOfFinitePresentation r :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing r
  letI : (smoothLocusNormalization r).Over (Spec (.of L)) :=
    ⟨fromSmoothLocusNormalization r ≫ r⟩
  Scheme.arithmeticGenus L (smoothLocusNormalization r)

/-- For a proper scheme of dimension at most one, the rank of prime-to-characteristic
Picard torsion is at most the sum of its arithmetic and geometric genera. Over an
algebraically closed field, equality for a reduced connected curve is equivalent to all
singularities being multicross (Stacks Project, Algebraic Curves, Lemma 18.6 and
Proposition 17.3). -/
def CurvePicardTorsionBoundStatement : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) (p : Y ⟶ Spec (.of k)) [IsProper p]
    (ℓ : ℕ) [Fact ℓ.Prime],
    topologicalKrullDim Y ≤ 1 → (ℓ : k) ≠ 0 →
    letI : Y.Over (Spec (.of k)) := ⟨p⟩
    let T := AddSubgroup.torsionBy (Additive Y.Pic) (ℓ : ℤ)
    letI : Module (ZMod ℓ) T := AddSubgroup.torsionBy.zmodModule
    let g := Scheme.arithmeticGenus k Y + curveGeometricGenus p
    Module.Finite (ZMod ℓ) T ∧ Module.finrank (ZMod ℓ) T ≤ g ∧
      (IsAlgClosed k → IsReduced Y → ConnectedSpace Y → topologicalKrullDim Y = 1 →
        (Module.finrank (ZMod ℓ) T = g ↔
          ∀ y : Y, (p.stalkMap y).hom.FormallySmooth ∨ IsMulticrossPoint p y))

end Langlands.AbelianScheme
