import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.Endoscopy.SimultaneousTransferQuotient

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- A clopen set saturated for rational twisted conjugacy. -/
structure OrbitCut {A : Type u} [Group A] {X : Type v} [TopologicalSpace X]
    (B : TwistedSpace A X) where
  carrier : Set X
  clopen : IsClopen carrier
  saturated : ∀ g p, B.conj g p ∈ carrier ↔ p ∈ carrier

namespace OrbitCut
section
variable {A : Type u} [Group A] {X : Type v} [TopologicalSpace X] {B : TwistedSpace A X}
  (U : OrbitCut B)

/-- Multiplication by the indicator preserves the test space without
requiring compactness of the cutting set. -/
def cut : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat X where
  toFun f := ⟨U.carrier.indicator f,
    ((⟨f, f.locallyConstant⟩ : LocallyConstant X ℂ).indicator U.clopen).isLocallyConstant,
    f.hasCompactSupport.mono (fun x hx => by
      by_contra h
      apply hx
      by_cases hm : x ∈ U.carrier
      · exact (Set.indicator_of_mem hm _).trans (not_ne_iff.mp h)
      · exact Set.indicator_of_notMem hm _)⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change U.carrier.indicator (fun x => f x + g x) x =
      U.carrier.indicator f x + U.carrier.indicator g x
    by_cases hx : x ∈ U.carrier <;> simp [hx]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change U.carrier.indicator (fun x => c • f x) x = c • U.carrier.indicator f x
    by_cases hx : x ∈ U.carrier <;> simp [hx]

theorem weighted (p : X) {H : Subgroup A} (h : H ≤ B.centralizer p) (ω : A →* ℂˣ)
    (f : SchwartzBruhat X) [Decidable (p ∈ U.carrier)] :
    weightedOrbit B p h ω (U.cut f) = if p ∈ U.carrier then weightedOrbit B p h ω f else 0 := by
  unfold weightedOrbit
  by_cases hc : H ≤ ω.ker
  · simp only [dite_eq_left hc]
    funext q
    induction q using Quotient.inductionOn with
    | _ a =>
      split
      · next hp =>
        rw [descend_mk, descend_mk]
        exact congrArg (fun z => (ω a : ℂ) * z) (Set.indicator_of_mem ((U.saturated a p).mpr hp) f)
      · next hp =>
        rw [descend_mk]
        exact (congrArg (fun z => (ω a : ℂ) * z)
          (Set.indicator_of_notMem (mt (U.saturated a p).mp hp) f)).trans (mul_zero _)
  · simp only [dite_eq_right hc, ite_self]

end

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {α : G ≅ G} (U : OrbitCut (rationalTwist α)) {D : Source α} (d : D.Converges)

theorem normalized (p : Regular α) (f : SchwartzBruhat (rationalPoints G))
    [Decidable (p.val ∈ U.carrier)] :
    (D.tests d).orbital p (U.cut f) =
      if p.val ∈ U.carrier then (D.tests d).orbital p f else 0 := by
  change sqrtDiscriminant α p.val * orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω
    (U.cut f) = _
  unfold orbital
  rw [U.weighted]
  split
  · rfl
  · simp

/-- The cutoff descends to the quotient by all regular orbital forms. -/
def project : (D.tests d).Q →ₗ[ℂ] (D.tests d).Q := by
  classical
  refine (D.tests d).kernel.liftQ ((D.tests d).classOf.comp U.cut) ?_
  intro f hf
  change (D.tests d).classOf (U.cut f) = 0
  apply (LinearMap.mem_ker (f := (D.tests d).classOf)).mp
  erw [Tests.ker_classOf, Tests.kernel, Submodule.mem_iInf]
  rw [Tests.kernel, Submodule.mem_iInf] at hf
  intro p
  change (D.tests d).orbital p (U.cut f) = 0
  erw [U.normalized d p f]
  split
  · exact hf p
  · rfl

theorem project_classOf (f : SchwartzBruhat (rationalPoints G)) :
    U.project d ((D.tests d).classOf f) = (D.tests d).classOf (U.cut f) := rfl

theorem eval (p : Regular α) (x : (D.tests d).Q) [Decidable (p.val ∈ U.carrier)] :
    (D.tests d).eval p (U.project d x) = if p.val ∈ U.carrier then (D.tests d).eval p x else 0 := by
  obtain ⟨f, rfl⟩ := (D.tests d).kernel.mkQ_surjective x
  exact U.normalized d p f

theorem idempotent (x : (D.tests d).Q) : U.project d (U.project d x) = U.project d x := by
  classical
  apply (orbitalQuotient (D.tests d)).2
  intro p
  erw [U.eval d, U.eval d]
  split <;> rfl

end OrbitCut
end Langlands.Endoscopy.SimultaneousTransfer
