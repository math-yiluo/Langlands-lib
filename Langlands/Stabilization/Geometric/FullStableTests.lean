import Langlands.Stabilization.Geometric.FullTestProducts
import Langlands.Stabilization.Geometric.LeviFullRows

/-! # Orbital tests for the unstable intersection on the unrestricted product -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer Langlands.TraceFormula
open Langlands.Stabilization.Ordinary.TestRestrictions MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u t w r

namespace Langlands.Stabilization.Geometric.FullTestProducts

section Tensor
variable {U : Type r} [Fintype U] (A : U → Tests.{u,w})

/-- Read an algebraic tensor of orbital classes at all tuples of arguments. -/
def tensorReading : PiTensorProduct ℂ (fun i => (A i).Q) →ₗ[ℂ] ((∀ i, (A i).Index) → ℂ) :=
  PiTensorProduct.lift (orbitalProduct fun i => regularValues (A i))

theorem tensorReading_injective : Function.Injective (tensorReading A) := by
  by_cases h : ∀ i, Nonempty (A i).Index
  · let E : ProductEvaluation (orbitalProduct fun i => regularValues (A i))
        (fun i => (A i).Index) :=
      ⟨fun i => regularValues (A i), fun i => regularValues_injective _, LinearMap.id,
        fun _ _ => rfl⟩
    exact E.lift_injective
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he : (LinearMap.id : PiTensorProduct ℂ (fun i => (A i).Q) →ₗ[ℂ] _) = 0 := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change PiTensorProduct.tprod ℂ x = 0
    apply (PiTensorProduct.tprod ℂ).map_coord_zero i
    apply regularValues_injective
    funext j
    exact (hi.false j).elim
  intro x y _
  exact (LinearMap.congr_fun he x).trans (LinearMap.congr_fun he y).symm

end Tensor

open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace
  component_group component_hausdorff component_locallyCompact place_secondCountable
  place_locallyCompact component_secondCountable points_nonempty

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} {H : V → Type t}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] (D : FullTestProducts TV H)
    {K : ArchCompact Z V} (B : LeviMeasuredPlaces.{u,w} ζ K)
    (a : ∀ i, H i →ₗ[ℂ] (B.places.tests i).Test)
    (ha : ∀ i, (B.places.embed i).comp (a i) = D.r i)
    {I : V → Type r} (d : ∀ i, I i → (B.places.tests i).Index →₀ ℂ)

/-- Ordinary evaluations before any stable summation. -/
def measuredValues : D.space →ₗ[ℂ] ((∀ i, (B.places.tests i).Index) → ℂ) :=
  D.evaluation.extend (orbitalProduct fun i => (LinearMap.pi (B.places.tests i).orbital).comp (a i))

theorem measuredValues_prod (f : ∀ i, H i) :
    D.measuredValues B a (D.prod f) =
      fun q => ∏ i, (B.places.tests i).orbital (q i) (a i (f i)) := by
  rw [measuredValues, ProductEvaluation.extend_product]
  rfl

include ha in
theorem measuredValues_integral (q : ∀ i, (B.places.tests i).Index) (f : D.space) :
    Integrable (B.fullPull q (onComponents G V f.val)) (B.fullMeasure q).ν ∧
      (∫ z, B.fullPull q (onComponents G V f.val) z ∂(B.fullMeasure q).ν) =
        D.measuredValues B a f q := by
  rcases f with ⟨f,hf⟩
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,_,rfl⟩ := h
    change _ ∧ _ = D.measuredValues B a (D.prod g) q
    rw [measuredValues_prod]
    apply B.full_product q _ (fun i => a i (g i))
    intro x
    change (∏ i, D.r i (g i) ⟨x.1 i,x.2 i⟩) = _
    simp only [← ha, LinearMap.comp_apply]
  | zero => change _ ∧ _ = D.measuredValues B a 0 q; simp
  | add x y hx hy h₁ h₂ =>
    change _ ∧ _ = D.measuredValues B a (⟨x,hx⟩ + ⟨y,hy⟩) q
    simp only [map_add, Pi.add_apply] at h₁ h₂ ⊢
    exact ⟨h₁.1.add h₂.1, (integral_add h₁.1 h₂.1).trans (congrArg₂ (· + ·) h₁.2 h₂.2)⟩
  | smul c x hx h =>
    change _ ∧ _ = D.measuredValues B a (c • (⟨x,hx⟩ : D.space)) q
    simp only [map_smul, Pi.smul_apply] at h ⊢
    exact ⟨h.1.smul c, (integral_smul c _).trans (congrArg (c • ·) h.2)⟩

abbrev localTransfer (i : V) := (B.localRows d i).classOf.comp (a i)

def rowReadings : D.space →ₗ[ℂ] ((∀ i, I i) → ℂ) := (tensorRows d).comp (D.measuredValues B a)

theorem rowReadings_eq : D.rowReadings B a d =
    (tensorReading (B.localRows d)).comp (D.evaluation.tensorTransfer (localTransfer B a d)) := by
  apply ProductEvaluation.ext_products (p := orbitalProduct D.r) (P := fun _ => True)
  intro f _
  change tensorRows d (D.measuredValues B a (D.prod f)) =
    tensorReading (B.localRows d) (D.evaluation.tensorTransfer (localTransfer B a d) (D.prod f))
  rw [measuredValues_prod, tensorRows_product d (fun i x => (B.places.tests i).orbital x (a i (f i))),
    ProductEvaluation.tensorTransfer_product, tensorReading, PiTensorProduct.lift.tprod]
  rfl

theorem rowReadings_ker : LinearMap.ker (D.rowReadings B a d) =
    LinearMap.ker (D.evaluation.tensorTransfer (localTransfer B a d)) := by
  rw [rowReadings_eq]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  rw [← map_zero (tensorReading (B.localRows d)), (tensorReading_injective _).eq_iff]

theorem twoPlaceZero_inf_rows (C J : ∀ i, Submodule ℂ (H i)) :
    twoPlaceZero D.prod C Set.univ J ⊓ LinearMap.ker (D.rowReadings B a d) =
      products D.prod (fun f => AtTwo C f ∧ (∀ i, f i ∈ J i) ∧ HasUnstable (localTransfer B a d) f) := by
  rw [rowReadings_ker]
  exact D.evaluation.twoPlaceZero_inf_ker C J _ _ (D.evaluation.tensorTransfer_product _)

end Langlands.Stabilization.Geometric.FullTestProducts
