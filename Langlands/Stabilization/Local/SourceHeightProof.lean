import Langlands.Stabilization.Local.SourceHeight
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.WeightedIntegrable

/-! # Cutting a regular orbital integral at its height -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open Endoscopy Endoscopy.SimultaneousTransfer GroupScheme HarmonicAnalysis QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {τ : M ≅ M}

local instance : TotallyDisconnectedSpace (rationalPoints M) :=
  rationalPoint_totallyDisconnectedSpace_of_localField F M.X

theorem rationalHeightChart_twist (o : heightLattice τ) (m : rationalPoints M) :
    (rationalHeightChart τ o).linear (Additive.ofMul (rationalPoints.map τ.hom m)) =
      (rationalHeightChart τ o).linear (Additive.ofMul m) := by
  apply Subtype.ext
  ext χ
  change (localHeight M (rationalPoints.map τ.hom m)).toAdd χ.val =
    (localHeight M m).toAdd χ.val
  have h : characterRestrict τ.hom χ.val = χ.val := sub_eq_zero.mp χ.property
  rw [← localHeight_restrict, h]

variable {A : Type v} [AddCommGroup A] (C : HeightChart (rationalPoints M) A)
    (hC : ∀ m, C.linear (Additive.ofMul (rationalPoints.map τ.hom m)) =
      C.linear (Additive.ofMul m))

include hC in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType M.X.hom] in
theorem height_twisted_conj (g m : rationalPoints M) :
    C.height ((rationalTwist τ).conj g m) = C.height m := by
  change C.origin + C.linear (-Additive.ofMul g + Additive.ofMul m +
    Additive.ofMul (rationalPoints.map τ.hom g)) = C.origin + C.linear (Additive.ofMul m)
  rw [map_add, map_add, map_neg, hC]
  abel

variable (S : Source τ)

include hC in
theorem weightedOrbit_cut (i : Regular τ) (b : A → ℂ) (f : rationalPoints M → ℂ) :
    weightedOrbit (rationalTwist τ) i.val (S.le i) S.ω (C.cut b f) =
      fun q => b (C.height i.val) * weightedOrbit (rationalTwist τ) i.val (S.le i) S.ω f q := by
  unfold weightedOrbit
  split
  · funext q
    induction q using Quotient.inductionOn with
    | _ g =>
      rw [descend_mk, descend_mk]
      change (S.ω g : ℂ) * (b (C.height ((rationalTwist τ).conj g i.val)) * _) = _
      rw [height_twisted_conj C hC, mul_left_comm]
  · funext q
    simp

variable [IsAffineHom M.X.hom]

/-- Assemble the chart from the normalized orbital forms with neutral
centralizer measures and character `S.ω`. -/
def sourceOrbitalChart (hC : ∀ m, C.linear (Additive.ofMul (rationalPoints.map τ.hom m)) =
    C.linear (Additive.ofMul m)) (h : S.Converges) : OrbitalChart C (Regular τ) where
  haar := measureFrame
  ht i := C.height i.val
  value := S.normalized h
  atHeight i b f := by
    change sqrtDiscriminant τ i.val * orbital (rationalTwist τ) i.val (S.le i) (S.neutral i)
      S.ω (C.cut b f) = b (C.height i.val) * (sqrtDiscriminant τ i.val *
        orbital (rationalTwist τ) i.val (S.le i) (S.neutral i) S.ω f)
    unfold orbital
    rw [weightedOrbit_cut C hC S, integral_const_mul, mul_left_comm]

theorem sourceHeight : SourceHeightStatement.{u,v} := by
  intro F _ _ _ _ _ M _ _ _ τ S
  let h := S.convergence semisimpleOrbitProper weightedIntegrable
  refine ⟨rationalHeightChart_twist, h, ?_⟩
  intro A _ C hC
  refine ⟨height_twisted_conj C hC, sourceOrbitalChart C S hC h, rfl, rfl, rfl, ?_⟩
  intro i f
  let y := C.height i.val
  have he : weightedOrbit (rationalTwist τ) i.val (S.le i) S.ω (C.slice y f) =
      weightedOrbit (rationalTwist τ) i.val (S.le i) S.ω f.val := by
    change weightedOrbit _ _ _ _ (C.cut (HeightChart.point y) f.val) = _
    rw [weightedOrbit_cut C hC S]
    simp [HeightChart.point, y]
  constructor
  · rw [← he]
    exact h i (C.slice y f)
  · change sqrtDiscriminant τ i.val * orbital (rationalTwist τ) i.val (S.le i)
      (S.neutral i) S.ω (C.slice y f) = _
    unfold orbital
    rw [he]

end Langlands.Stabilization.Local
