import Langlands.BaseChange.CyclicInductionMultiplicationDiscriminant
import Langlands.Weil.Local.ExtensionResidue

/-! # Integral multiplication coordinates over isomorphic lower fields -/

noncomputable section

namespace Langlands.BaseChange

universe u v w

section Algebra

variable {B : Type u} {C : Type v} {A : Type w}
  [Field B] [Field C] [Field A] [Algebra B A] [Algebra C A]
  (e : B ≃+* C) (he : ∀ a, algebraMap C A (e a) = algebraMap B A a)

/-- Use the same basis vectors when the coefficient-field isomorphism
commutes with the two inclusions in the ambient field. -/
def basisWithEquivalentCoefficients {ι : Type*} (b : Module.Basis ι B A) :
    Module.Basis ι C A :=
  b.mapCoeffs e (fun a x => by rw [Algebra.smul_def, Algebra.smul_def, he a])

theorem basisWithEquivalentCoefficients_repr {ι : Type*} (b : Module.Basis ι B A)
    (x : A) (i : ι) :
    (basisWithEquivalentCoefficients e he b).repr x i = e (b.repr x i) := by
  simp [basisWithEquivalentCoefficients, Module.Basis.mapCoeffs]

/-- Multiplication by a common ambient unit has corresponding matrix entries. -/
theorem multiplicationMatrix_basisWithEquivalentCoefficients {n : ℕ}
    (b : Module.Basis (Fin n) B A) (a : Aˣ) :
    Matrix.GeneralLinearGroup.map e.toRingHom (multiplicationMatrix b a) =
      multiplicationMatrix (basisWithEquivalentCoefficients e he b) a := by
  apply Units.ext
  ext i j
  change e (Algebra.leftMulMatrix b (a : A) i j) =
    Algebra.leftMulMatrix (basisWithEquivalentCoefficients e he b) (a : A) i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    basisWithEquivalentCoefficients_repr]
  simp only [basisWithEquivalentCoefficients, Module.Basis.mapCoeffs_apply]

end Algebra

/-- Integral coordinates and multiplication matrices transport together
over an ambient-compatible isomorphism of lower fields. -/
def HoweFactorizationIntegralBasisTransportStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B : PadicField.{u} p) (C : PadicField.{v} p)
    (A : PadicField.{w} p) [Algebra B.Carrier A.Carrier] [Algebra C.Carrier A.Carrier]
    (e : B.Carrier ≃ₐ[Padic p] C.Carrier)
    (he : ∀ a, algebraMap C.Carrier A.Carrier (e a) = algebraMap B.Carrier A.Carrier a)
    (n : ℕ) (b : Module.Basis (Fin n) B.Carrier A.Carrier),
    let c := basisWithEquivalentCoefficients e.toRingEquiv he b
    ((∀ x, x ∈ A.canonicalTopologicalData.Integers ↔
        ∀ i, b.repr x i ∈ B.canonicalTopologicalData.Integers) ↔
      ∀ x, x ∈ A.canonicalTopologicalData.Integers ↔
        ∀ i, c.repr x i ∈ C.canonicalTopologicalData.Integers) ∧
    ∀ a : A.Carrierˣ, Matrix.GeneralLinearGroup.map e.toRingHom (multiplicationMatrix b a) =
      multiplicationMatrix c a

theorem howeFactorizationIntegralBasisTransport :
    HoweFactorizationIntegralBasisTransportStatement.{u,v,w} := by
  intro p _ B C A _ _ e he n b c
  refine ⟨?_, multiplicationMatrix_basisWithEquivalentCoefficients e.toRingEquiv he b⟩
  have hmem (x : B.Carrier) :
      e x ∈ C.canonicalTopologicalData.Integers ↔
        x ∈ B.canonicalTopologicalData.Integers := by
    rw [← C.canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers,
      ← B.canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers,
      show C.canonicalNorm (e x) = B.canonicalNorm x from
        Weil.Local.canonicalNorm_map B C e.toAlgHom x]
  have hcoeff (x : A.Carrier) (i : Fin n) :
      c.repr x i ∈ C.canonicalTopologicalData.Integers ↔
        b.repr x i ∈ B.canonicalTopologicalData.Integers :=
    (iff_of_eq (congrArg (· ∈ C.canonicalTopologicalData.Integers)
      (basisWithEquivalentCoefficients_repr e.toRingEquiv he b x i))).trans
      (hmem (b.repr x i))
  simp only [hcoeff]

end Langlands.BaseChange
