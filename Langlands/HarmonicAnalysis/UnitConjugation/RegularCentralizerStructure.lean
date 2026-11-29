import Langlands.Algebra.SemisimpleScalarExtensionProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularMatrixProduct
import Langlands.HarmonicAnalysis.UnitConjugation.RegularScalarExtension
import Langlands.HarmonicAnalysis.UnitConjugation.SplitDiagonalCentralizer
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-! # The centralizer slice at a regular element -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Algebra.TensorProduct Matrix Module
open scoped TensorProduct

universe u v

private theorem centralPowers_image_algEquiv
    {F : Type*} [Field F] {A B : Type*} [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (e : A ≃ₐ[F] B) (x : A) : e '' centralPowers F x = centralPowers F (e x) := by
  have hZ {z : A} (hz : z ∈ Subalgebra.center F A) : e z ∈ Subalgebra.center F B := by
    rw [← Subalgebra.map_center_eq e]
    exact ⟨z, hz, rfl⟩
  have hZ' {z : B} (hz : z ∈ Subalgebra.center F B) : e.symm z ∈ Subalgebra.center F A := by
    rw [← Subalgebra.map_center_eq e.symm]
    exact ⟨z, hz, rfl⟩
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, n, rfl⟩, rfl⟩
    exact ⟨e z, hZ hz, n, by rw [map_mul, map_pow]⟩
  · rintro ⟨z, hz, n, rfl⟩
    exact ⟨e.symm z * x ^ n, ⟨_, hZ' hz, n, rfl⟩, by simp⟩

private theorem span_centralPowers_le_baseChange
    {F E A : Type*} [Field F] [Field E] [Algebra F E]
    [Ring A] [Algebra F A] [FiniteDimensional F A] (x : A) :
    Submodule.span E (centralPowers E ((1 : E) ⊗ₜ[F] x)) ≤
      (Submodule.span F (centralPowers F x)).baseChange E := by
  let xE := (1 : E) ⊗ₜ[F] x
  let W := (Submodule.span F (centralPowers F x)).baseChange E
  rw [Submodule.span_le]
  rintro _ ⟨z, hz, n, rfl⟩
  change z * xE ^ n ∈ W
  have hz' : z ∈ (Subalgebra.center F A).toSubmodule.baseChange E := by
    rwa [center_toSubmodule_baseChange E]
  rw [Submodule.baseChange_eq_span] at hz'
  refine Submodule.span_induction (p := fun y _ => y * xE ^ n ∈ W) ?_ ?_ ?_ ?_ hz'
  · rintro _ ⟨y, hy, rfl⟩
    change ((1 : E) ⊗ₜ[F] y) * xE ^ n ∈ W
    rw [show xE ^ n = (1 : E) ⊗ₜ[F] (x ^ n) from
      (map_pow (includeRight : A →ₐ[F] E ⊗[F] A) x n).symm,
      tmul_mul_tmul, mul_one]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.subset_span ⟨y, hy, n, rfl⟩)
  · rw [zero_mul]; exact W.zero_mem
  · intro y z _ _ hy hz
    rw [add_mul]
    exact W.add_mem hy hz
  · intro a z _ hz
    rw [smul_mul_assoc]
    exact W.smul_mem a hz

/-- A regular element in a finite-dimensional semisimple algebra has a
commutative reduced centralizer complementary to the commutator image. Its
centralizer is spanned by central multiples of its powers. -/
def RegularCentralizerStructureStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSemisimpleRing A] (x : A), x ∈ regularSet F A →
    let C := Subalgebra.centralizer F ({x} : Set A)
    IsCompl (adjointEndomorphism F x).range C.toSubmodule ∧
      Submodule.span F (centralPowers F x) = C.toSubmodule ∧
      (∀ y z : C, y * z = z * y) ∧ IsReduced C

theorem regularCentralizerStructure : RegularCentralizerStructureStatement.{u, v} := by
  classical
  intro F _ _ A _ _ _ _ x hx
  let E := AlgebraicClosure F
  let A' := E ⊗[F] A
  let x' : A' := (1 : E) ⊗ₜ[F] x
  let C := Subalgebra.centralizer F ({x} : Set A)
  let L := adjointEndomorphism F x
  let : IsSemisimpleRing A' := Langlands.Algebra.semisimpleScalarExtension F E A inferInstance
    (Or.inl inferInstance)
  have hx' : x' ∈ regularSet E A' := (regularScalarExtension F E A).2 x |>.mpr hx
  obtain ⟨m, d, _, ⟨e₀⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed E A'
  obtain ⟨a, e, ha, he⟩ := (regularMatrixProduct E A' (Fin m) d e₀).2 x' hx'
  let P := ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) E
  let D : P := fun i => diagonal (a i)
  have he' : e x' = D := he
  let CD := Subalgebra.centralizer E ({D} : Set P)
  let LD := adjointEndomorphism E D
  obtain ⟨hComplD, hSpanD, ⟨eD⟩⟩ := splitDiagonalCentralizer E (Fin m) d a ha
  let j₀ : A →ₐ[F] A' := includeRight
  let j : A →ₐ[F] P := (e.restrictScalars F).toAlgHom.comp j₀
  have hInj₀ : Function.Injective j₀ :=
    includeRight_injective (FaithfulSMul.algebraMap_injective F E)
  have hInj : Function.Injective j := e.injective.comp hInj₀
  have hjx : j x = D := he
  have hjC (y : A) (hy : y ∈ C) : j y ∈ CD := by
    apply (IdempotentCentralizer.mem_centralizer_singleton_iff E).mpr
    rw [← hjx, ← map_mul, ← map_mul]
    exact congrArg j ((IdempotentCentralizer.mem_centralizer_singleton_iff F).mp hy)
  have hjL (y : A) : j (L y) = LD (j y) := by
    rw [adjointEndomorphism_apply, adjointEndomorphism_apply, map_sub, map_mul, map_mul, hjx]
  have hCompl : IsCompl L.range C.toSubmodule := by
    rw [centralizer_singleton_toSubmodule_eq_ker]
    refine (Submodule.isCompl_iff_disjoint L.range L.ker L.finrank_range_add_finrank_ker.ge).2 ?_
    rw [Submodule.disjoint_def]
    rintro _ ⟨y, rfl⟩ hy
    have hcy : L y ∈ C.toSubmodule := by rwa [centralizer_singleton_toSubmodule_eq_ker]
    have hr : j (L y) ∈ LD.range := ⟨j y, (hjL y).symm⟩
    apply hInj
    rw [map_zero]
    exact Submodule.disjoint_def.mp hComplD.disjoint _ hr (hjC _ hcy)
  have hSpan : Submodule.span F (centralPowers F x) = C.toSubmodule := by
    apply le_antisymm (Submodule.span_le.mpr (centralPowers_subset_centralizer x))
    rw [← Submodule.baseChange_le_iff (A := E), (centralizerScalarExtension F E A).2 x |>.1]
    refine le_trans ?_ (span_centralPowers_le_baseChange (E := E) x)
    intro y hy
    have hEy : e y ∈ CD := by
      apply (IdempotentCentralizer.mem_centralizer_singleton_iff E).mpr
      rw [← he', ← map_mul, ← map_mul]
      exact congrArg e ((IdempotentCentralizer.mem_centralizer_singleton_iff E).mp hy)
    have hM : e y ∈ (Submodule.span E (centralPowers E x')).map e.toLinearEquiv.toLinearMap := by
      rw [← Submodule.span_image, show (⇑e.toLinearEquiv.toLinearMap : A' → P) = e from rfl,
        centralPowers_image_algEquiv, he', hSpanD]
      exact hEy
    obtain ⟨z, hz, hzy⟩ := hM
    exact (e.injective hzy) ▸ hz
  let f := (j.comp C.val).codRestrict (CD.restrictScalars F) (fun y => hjC y.val y.property)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (hInj (congrArg Subtype.val h))
  let φ := (CD.ofRestrictScalars F eD.toAlgHom).comp f
  have hφ : Function.Injective φ := eD.injective.comp hf
  refine ⟨hCompl, hSpan, fun y z => hφ ?_, ⟨fun y hy => hφ ?_⟩⟩
  · rw [map_mul, map_mul, mul_comm]
  · rw [map_zero]
    exact (hy.map φ).eq_zero

end Langlands.HarmonicAnalysis.UnitConjugation
