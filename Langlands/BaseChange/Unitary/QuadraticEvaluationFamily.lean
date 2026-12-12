import Langlands.BaseChange.Unitary.CompletedCoefficientEvaluations

/-! # Paired evaluations and scalar coordinates in a quadratic algebra -/

noncomputable section

set_option autoImplicit false

open Topology

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

private theorem traceZero_parts (t : C.Mˣ)
    (ht : C.unitary.coefficientConjugation (t : C.M) = -(t : C.M)) (a b : S) :
    let x := C.scalar a + C.scalar b * (t : C.M)
    x + C.unitary.coefficientConjugation x = C.scalar a * 2 ∧
      (x - C.unitary.coefficientConjugation x) * ↑(t⁻¹) = C.scalar b * 2 := by
  dsimp only
  rw [map_add, map_mul, C.coefficientConjugation_scalar, C.coefficientConjugation_scalar, ht]
  constructor
  · ring
  · calc
      (C.scalar a + C.scalar b * (t : C.M) -
        (C.scalar a + C.scalar b * -(t : C.M))) * ↑(t⁻¹) =
          (C.scalar b * 2) * ((t : C.M) * ↑(t⁻¹)) := by ring
      _ = C.scalar b * 2 := by rw [Units.mul_inv, mul_one]

/-- In the presence of a trace-zero unit, scalar coordinates are a homeomorphism. -/
def traceZeroCoordinates (h₂ : IsUnit (2 : S)) (t : C.Mˣ)
    (ht : C.unitary.coefficientConjugation (t : C.M) = -(t : C.M)) : S × S ≃ₜ C.M := by
  let c := C.unitary.coefficientConjugation
  let R := C.scalar ((h₂.unit⁻¹ : Sˣ) : S)
  have hR : (2 : C.M) * R = 1 := by
    change (2 : C.M) * C.scalar ((h₂.unit⁻¹ : Sˣ) : S) = 1
    rw [← map_ofNat C.scalar 2, ← map_mul]
    simpa only [h₂.unit_spec, map_one] using congrArg C.scalar (Units.mul_inv h₂.unit)
  let f : S × S → C.M := fun p => C.scalar p.1 + C.scalar p.2 * (t : C.M)
  have hfst (p : S × S) : (f p + c (f p)) * R = C.scalar p.1 := by
    rw [(C.traceZero_parts t ht p.1 p.2).1, mul_assoc, hR, mul_one]
  have hsnd (p : S × S) : ((f p - c (f p)) * ↑(t⁻¹)) * R = C.scalar p.2 := by
    rw [(C.traceZero_parts t ht p.1 p.2).2, mul_assoc, hR, mul_one]
  let e : S × S ≃ C.M := Equiv.ofBijective f ⟨by
    intro p q hpq
    exact Prod.ext (C.scalar_closedEmbedding.injective (by rw [← hfst p, ← hfst q, hpq]))
      (C.scalar_closedEmbedding.injective (by rw [← hsnd p, ← hsnd q, hpq])), by
    intro x
    obtain ⟨a, b, he⟩ := C.exists_scalar_add_traceZero h₂ t ht x
    exact ⟨(a, b), he.symm⟩⟩
  have hc : Continuous c :=
    continuous_pi fun w => (C.unitary.continuous_c w).comp (continuous_apply (C.unitary.bar w))
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact (C.scalar_closedEmbedding.continuous.comp continuous_fst).add
      ((C.scalar_closedEmbedding.continuous.comp continuous_snd).mul continuous_const)
  · apply Continuous.prodMk
    · apply C.scalar_closedEmbedding.isEmbedding.continuous_iff.mpr
      have he (x : C.M) : C.scalar (e.symm x).1 = (x + c x) * R := by
        rw [← hfst (e.symm x), show f (e.symm x) = x from e.apply_symm_apply x]
      change Continuous (fun x : C.M => C.scalar (e.symm x).1)
      simp only [he]
      exact (continuous_id.add hc).mul (continuous_const (y := R))
    · apply C.scalar_closedEmbedding.isEmbedding.continuous_iff.mpr
      have he (x : C.M) : C.scalar (e.symm x).2 = ((x - c x) * ↑(t⁻¹)) * R := by
        rw [← hsnd (e.symm x), show f (e.symm x) = x from e.apply_symm_apply x]
      change Continuous (fun x : C.M => C.scalar (e.symm x).2)
      simp only [he]
      exact ((continuous_id.sub hc).mul (continuous_const (y := (↑(t⁻¹) : C.M)))).mul
        (continuous_const (y := R))

@[simp] theorem traceZeroCoordinates_apply (h₂ : IsUnit (2 : S)) (t : C.Mˣ)
    (ht : C.unitary.coefficientConjugation (t : C.M) = -(t : C.M)) (a b : S) :
    C.traceZeroCoordinates h₂ t ht (a, b) = C.scalar a + C.scalar b * (t : C.M) := rfl

end SimilitudeModel

variable {S K : Type*} [CommRing S] [TopologicalSpace S] [Field K] [CharZero K]
  {I : Type*} {n : ℕ} (C : SimilitudeModel S n)

/-- A family of evaluations of a quadratic coefficient algebra, each over its scalar map. -/
structure QuadraticEvaluationFamily where
  scalar : S →+* (I → K)
  coordinate : I → C.M →+* K
  map_scalar (i : I) (a : S) : coordinate i (C.scalar a) = scalar a i
  two_isUnit : IsUnit (2 : S)
  traceZero : C.Mˣ
  conjugate_traceZero :
    C.unitary.coefficientConjugation (traceZero : C.M) = -(traceZero : C.M)

namespace QuadraticEvaluationFamily

variable {C} (Q : QuadraticEvaluationFamily (K := K) (I := I) C)

/-- The two evaluations at a given scalar coordinate. -/
def pair (i : I) : C.M →+* K × K :=
  (Q.coordinate i).prod ((Q.coordinate i).comp C.unitary.coefficientConjugation.toRingHom)

/-- The nonzero trace-zero parameter in an evaluation coordinate. -/
abbrev value (i : I) : K := Q.coordinate i (Q.traceZero : C.M)

omit [CharZero K] in
theorem value_ne_zero (i : I) : Q.value i ≠ 0 :=
  (Units.map (Q.coordinate i).toMonoidHom Q.traceZero).ne_zero

omit [CharZero K] in
theorem pair_formula (i : I) (a b : S) :
    Q.pair i (C.scalar a + C.scalar b * (Q.traceZero : C.M)) =
      (Q.scalar a i + Q.scalar b i * Q.value i, Q.scalar a i - Q.scalar b i * Q.value i) := by
  apply Prod.ext
  · change Q.coordinate i (C.scalar a + C.scalar b * (Q.traceZero : C.M)) = _
    rw [map_add, map_mul, Q.map_scalar, Q.map_scalar]
  · change Q.coordinate i
      (C.unitary.coefficientConjugation (C.scalar a + C.scalar b * (Q.traceZero : C.M))) = _
    rw [map_add, map_mul, C.coefficientConjugation_scalar, C.coefficientConjugation_scalar,
      Q.conjugate_traceZero, map_add, map_mul, map_neg, Q.map_scalar, Q.map_scalar, mul_neg,
      ← sub_eq_add_neg]

/-- Recover the invariant scalar coordinate by taking the average. -/
def firstScalar (x : I → K × K) (i : I) : K := ((x i).1 + (x i).2) / 2

/-- Recover the coefficient of the trace-zero parameter. -/
def secondScalar (x : I → K × K) (i : I) : K :=
  ((x i).1 - (x i).2) / (2 * Q.value i)

theorem scalar_of_pair (x : I → K × K) (i : I) :
    (firstScalar x i + Q.secondScalar x i * Q.value i,
      firstScalar x i - Q.secondScalar x i * Q.value i) = x i := by
  apply Prod.ext <;> dsimp only [firstScalar, secondScalar] <;> field_simp [Q.value_ne_zero] <;> ring

theorem scalars_of_coordinates (a b : S) :
    let x := fun i => Q.pair i (C.scalar a + C.scalar b * (Q.traceZero : C.M))
    firstScalar x = Q.scalar a ∧ Q.secondScalar x = Q.scalar b := by
  constructor <;> funext i <;> dsimp only [firstScalar, secondScalar] <;> rw [pair_formula] <;>
    dsimp only <;> field_simp [Q.value_ne_zero] <;> ring

/-- Both recovered scalars must lie in the scalar algebra in order for the evaluations
to lie in the image of the quadratic algebra. -/
theorem mem_range_pair (x : I → K × K) :
    x ∈ Set.range (fun b : C.M => fun i => Q.pair i b) ↔
      firstScalar x ∈ Set.range Q.scalar ∧ Q.secondScalar x ∈ Set.range Q.scalar := by
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨a, b, rfl⟩ := C.exists_scalar_add_traceZero Q.two_isUnit Q.traceZero
      Q.conjugate_traceZero b
    have h := Q.scalars_of_coordinates a b
    exact ⟨⟨a, h.1.symm⟩, ⟨b, h.2.symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨C.scalar a + C.scalar b * (Q.traceZero : C.M), funext fun i => ?_⟩
    change Q.pair i (C.scalar a + C.scalar b * (Q.traceZero : C.M)) = x i
    rw [Q.pair_formula, ha, hb, Q.scalar_of_pair]

variable [TopologicalSpace K] [IsTopologicalRing K]

theorem isEmbedding_pair (h : IsEmbedding Q.scalar) :
    IsEmbedding (fun b : C.M => fun i => Q.pair i b) := by
  let e := C.traceZeroCoordinates Q.two_isUnit Q.traceZero Q.conjugate_traceZero
  have hcomp : Continuous (fun p : S × S => fun i => Q.pair i (e p)) := by
    apply continuous_pi
    intro i
    have he (p : S × S) :
        Q.pair i (e p) =
          (Q.scalar p.1 i + Q.scalar p.2 i * Q.value i,
            Q.scalar p.1 i - Q.scalar p.2 i * Q.value i) :=
      Q.pair_formula i p.1 p.2
    simp only [he]
    have h₁ : Continuous (fun p : S × S => Q.scalar p.1 i) :=
      (continuous_apply i).comp (h.continuous.comp continuous_fst)
    have h₂ : Continuous (fun p : S × S => Q.scalar p.2 i * Q.value i) :=
      ((continuous_apply i).comp (h.continuous.comp continuous_snd)).mul continuous_const
    exact (h₁.add h₂).prodMk (h₁.sub h₂)
  have hc : Continuous (fun b : C.M => fun i => Q.pair i b) := by
    simpa only [Function.comp_def, e.apply_symm_apply] using hcomp.comp e.symm.continuous
  let g : (I → K × K) → (I → K) × (I → K) := fun x => (firstScalar x, Q.secondScalar x)
  have hg : Continuous g := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i
    · exact (((continuous_apply i).fst).add (continuous_apply i).snd).div_const _
    · exact (((continuous_apply i).fst).sub (continuous_apply i).snd).div_const _
  refine IsEmbedding.of_comp hc hg ?_
  have he : g ∘ (fun b : C.M => fun i => Q.pair i b) =
      (Prod.map Q.scalar Q.scalar) ∘ e.symm := by
    funext x
    obtain ⟨p, rfl⟩ := e.surjective x
    rcases p with ⟨a, b⟩
    change g (fun i => Q.pair i (e (a, b))) = Prod.map Q.scalar Q.scalar (e.symm (e (a, b)))
    rw [e.symm_apply_apply]
    exact Prod.ext (Q.scalars_of_coordinates a b).1 (Q.scalars_of_coordinates a b).2
  rw [he]
  exact (h.prodMap h).comp e.symm.isEmbedding

end QuadraticEvaluationFamily

end Langlands.BaseChange.Unitary
