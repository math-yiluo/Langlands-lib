import Langlands.Endoscopy.SimultaneousTransferQuotient
import Langlands.Representation.RestrictedTensor.Exactness
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Orbital equivalence on algebraic restricted tensor products -/

noncomputable section

open Langlands.Endoscopy.SimultaneousTransfer Langlands.RestrictedTensor Langlands.FiniteTensor
open scoped Classical

namespace Langlands.Endoscopy.Global

universe w u v

/-- Orbital test spaces in fixed Haar coordinates, with a reference family.
Only the entries outside the exceptional set are used for extending tests. -/
structure OrbitalFamily (ι : Type w) where
  atPlace : ι → Tests.{u,v}
  unit : ∀ i, (atPlace i).Test

namespace OrbitalFamily

variable {ι : Type w} (A : OrbitalFamily.{w,u,v} ι)

abbrev Local (i : ι) := (A.atPlace i).Test
abbrev LocalQ (i : ι) := (A.atPlace i).Q
abbrev At (V : Finset ι) := Stage ℂ A.Local V
abbrev AtQ (V : Finset ι) := Stage ℂ A.LocalQ V
abbrev Test (E : Finset ι) := Space ℂ A.Local E A.unit
abbrev unitQ (i : ι) : A.LocalQ i := (A.atPlace i).classOf (A.unit i)
abbrev Q (E : Finset ι) := Space ℂ A.LocalQ E A.unitQ

def includeAt {E : Finset ι} (V : Index E) : A.At V.1 →ₗ[ℂ] A.Test E :=
  of ℂ A.Local E A.unit V

def includeAtQ {E : Finset ι} (V : Index E) : A.AtQ V.1 →ₗ[ℂ] A.Q E :=
  of ℂ A.LocalQ E A.unitQ V

def classAt (V : Finset ι) : A.At V →ₗ[ℂ] A.AtQ V :=
  PiTensorProduct.map (fun i : V => (A.atPlace i).classOf)

def classOf (E : Finset ι) : A.Test E →ₗ[ℂ] A.Q E :=
  RestrictedTensor.map E E A.unit A.unitQ (fun i => (A.atPlace i).classOf)
    (Filter.Eventually.of_forall fun _ => rfl)

/-- Product orbital integral extended linearly to arbitrary finite sums. -/
def orbitalAt (V : Finset ι) (j : ∀ i : V, (A.atPlace i).Index) : A.At V →ₗ[ℂ] ℂ :=
  productFunctional (fun i : V => (A.atPlace i).orbital (j i))

@[simp] theorem orbitalAt_tprod (V : Finset ι) (j : ∀ i : V, (A.atPlace i).Index)
    (x : ∀ i : V, A.Local i) :
    A.orbitalAt V j (PiTensorProduct.tprod ℂ x) = ∏ i : V, (A.atPlace i).orbital (j i) (x i) :=
  productFunctional_tprod _ _

theorem classAt_surjective (V : Finset ι) : Function.Surjective (A.classAt V) := by
  intro y
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    choose x hx using fun i : V => (A.atPlace i).kernel.mkQ_surjective (v i)
    refine ⟨c • PiTensorProduct.tprod ℂ x, ?_⟩
    rw [map_smul, classAt, PiTensorProduct.map_tprod]
    exact congrArg (fun z => c • PiTensorProduct.tprod ℂ z) (funext hx)
  | add y z hy hz =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨w, rfl⟩ := hz
    exact ⟨x + w, map_add _ _ _⟩

theorem classOf_surjective (E : Finset ι) : Function.Surjective (A.classOf E) :=
  map_surjective_of_surjective _ _ _ _ _ _ (fun i => (A.atPlace i).kernel.mkQ_surjective)

@[simp] theorem classOf_includeAt {E : Finset ι} (V : Index E) (x : A.At V.1) :
    A.classOf E (A.includeAt V x) = A.includeAtQ V (A.classAt V.1 x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, classAt, PiTensorProduct.map_tprod]
    exact congrArg (c • ·) (map_pure_of_preserves E E A.unit A.unitQ
      (fun i => (A.atPlace i).classOf) (Filter.Eventually.of_forall fun _ => rfl)
      V V.2 (fun _ _ => rfl) v)
  | add y z hy hz => simp only [map_add, hy, hz]

/-- Separation even for infinite-dimensional local quotients. -/
theorem classAt_eq_iff (V : Finset ι) (x y : A.At V) :
    A.classAt V x = A.classAt V y ↔ ∀ j, A.orbitalAt V j x = A.orbitalAt V j y := by
  let L (i : V) := (A.atPlace i).eval
  have pull (j : ∀ i : V, (A.atPlace i).Index) (z : A.At V) :
      productFunctional (fun i : V => L i (j i)) (A.classAt V z) = A.orbitalAt V j z :=
    productFunctional_map _ _ _
  constructor
  · intro h j
    rw [← pull, ← pull, h]
  · intro h
    apply sub_eq_zero.mp
    refine productFunctional_separates L ?_ _ ?_
    · intro i z hz
      apply (orbitalQuotient (A.atPlace i)).2
      intro j
      rw [map_zero]
      exact hz j
    · intro j
      rw [map_sub, pull, pull, h, sub_self]

/-- Orbital equivalence is equality of all orbital products at some common stage. -/
def Equivalent {E : Finset ι} (x y : A.Test E) : Prop :=
  ∃ (V : Index E) (f g : A.At V.1), x = A.includeAt V f ∧ y = A.includeAt V g ∧
    ∀ j, A.orbitalAt V.1 j f = A.orbitalAt V.1 j g

theorem classOf_eq_iff {E : Finset ι} (x y : A.Test E) :
    A.classOf E x = A.classOf E y ↔ A.Equivalent x y := by
  constructor
  · obtain ⟨S, f, rfl⟩ := exists_of E A.unit x
    obtain ⟨T, g, rfl⟩ := exists_of E A.unit y
    change A.classOf E (A.includeAt S f) = A.classOf E (A.includeAt T g) → _
    rw [classOf_includeAt, classOf_includeAt, includeAtQ, includeAtQ, of_eq_iff]
    rintro ⟨V, hS, hT, h⟩
    refine ⟨V, transition A.unit hS f, transition A.unit hT g,
      (of_transition E A.unit hS f).symm, (of_transition E A.unit hT g).symm,
      (A.classAt_eq_iff _ _ _).mp ?_⟩
    have step {U : Index E} (hu : U ≤ V) (a : A.At U.1) :
        A.classAt V.1 (transition A.unit hu a) = transition A.unitQ hu (A.classAt U.1 a) := by
      induction a using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        simp only [map_smul, transition_tprod, classAt, PiTensorProduct.map_tprod]
        congr 2
        funext i
        by_cases hi : i.val ∈ U.1 <;> simp [extend, hi, unitQ]
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [step hS, step hT, h]
  · rintro ⟨V, f, g, rfl, rfl, h⟩
    rw [classOf_includeAt, classOf_includeAt, (A.classAt_eq_iff _ _ _).mpr h]

end OrbitalFamily
end Langlands.Endoscopy.Global
