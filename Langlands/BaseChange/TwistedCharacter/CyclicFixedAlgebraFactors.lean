import Langlands.BaseChange.TwistedCharacter.CyclicAssociatedCentralizerCenters
import Langlands.ClassFieldTheory.Local.PairedFactorCommonSubfield

/-! # Simple factors of the twisted fixed algebra paired with the matrix factors of a commutant

Let `σ` be a cyclic automorphism of order `l` of a field `E` over `F`, `δ ∈ GL_n(E)` and
`x ∈ GL_n(F)` semisimple with `a⁻¹ N(δ) a = x`. For any identification
`C_x ≅ ∏ᵢ M_{dᵢ}(Kᵢ)` of the commutant of `x`, the twisted fixed algebra `T` of `δ` (lifted to the
universe of `F`) acquires the scalar extension isomorphism `E ⊗ T ≅ E ⊗ ∏ᵢ M_{dᵢ}(Kᵢ)` and the
compatible identification of centres. Its paired factors are central simple over `Kᵢ` of reduced
degree `dᵢ`, and over local fields each shares a subfield of degree `dᵢ` with `M_{dᵢ}(Kᵢ)`. -/

noncomputable section

open scoped TensorProduct
open Module Langlands.Algebra

namespace Langlands.BaseChange

universe v

/-- Isomorphic algebras have isomorphic centres. -/
def centerAlgEquiv {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
    [Algebra R B] (e : A ≃ₐ[R] B) : Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B where
  toFun z := ⟨e z, by
    rw [Subalgebra.mem_center_iff]
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp z.property a]⟩
  invFun z := ⟨e.symm z, by
    rw [Subalgebra.mem_center_iff]
    intro b
    obtain ⟨a, rfl⟩ := e.symm.surjective b
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp z.property a]⟩
  left_inv z := Subtype.ext (e.symm_apply_apply _)
  right_inv z := Subtype.ext (e.apply_symm_apply _)
  map_mul' z z' := Subtype.ext (map_mul e _ _)
  map_add' z z' := Subtype.ext (map_add e _ _)
  commutes' t := Subtype.ext (e.commutes t)

@[simp] theorem centerAlgEquiv_apply_val {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (z : Subalgebra.center R A) :
    (centerAlgEquiv e z : B) = e z := rfl

variable {F : Type v} [Field F] {E : Type} [Field E] [Algebra F E] {n l : ℕ} {σ : E ≃ₐ[F] E}
  (hσ : IsCyclicAlgebra σ l) (δ : GeneralLinear n E) (x : GeneralLinear n F)
  (a : GeneralLinear n E) (ha : a⁻¹ * cyclicNorm σ l δ * a = baseChange F E n x)
  (hx : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' x.val))
  {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type v} [∀ i, Field (K i)]
  [∀ i, Algebra F (K i)] {d : ι → ℕ}
  (eA : Subalgebra.centralizer F {x.val} ≃ₐ[F] MatrixProduct K d)

/-- The twisted fixed algebra of `δ`, lifted to the universe of `F`. -/
abbrev LiftedTwistedFixed (σ : E ≃ₐ[F] E) (δ : GeneralLinear n E) : Type v :=
  ULift.{v} (adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ))

/-- The scalar extension isomorphism `E ⊗ T ≅ E ⊗ ∏ᵢ M_{dᵢ}(Kᵢ)`: conjugation by the norm
conjugator `a`, followed by the identification of the commutant of `x`. -/
def liftedFixedScalarEquiv :
    E ⊗[F] LiftedTwistedFixed σ δ ≃ₐ[E] E ⊗[F] MatrixProduct K d :=
  (Algebra.TensorProduct.congr AlgEquiv.refl ULift.algEquiv).trans
    ((cyclicAssociatedCentralizerEquiv hσ δ x a ha).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl eA))

omit [Fintype ι] [DecidableEq ι] in
theorem liftedFixedScalarEquiv_tmul (t : E) (Y : LiftedTwistedFixed σ δ) :
    liftedFixedScalarEquiv hσ δ x a ha eA (t ⊗ₜ[F] Y) =
      Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) eA
        (cyclicAssociatedCentralizerEquiv hσ δ x a ha (t ⊗ₜ[F] Y.down)) := rfl

/-- The identification of the centre of `T` with the centre of `∏ᵢ M_{dᵢ}(Kᵢ)`. -/
def liftedFixedCenterEquiv :
    Subalgebra.center F (LiftedTwistedFixed σ δ) ≃ₐ[F]
      Subalgebra.center F (MatrixProduct K d) :=
  (centerAlgEquiv ULift.algEquiv).trans
    ((cyclicAssociatedCenterEquiv hσ δ x a ha hx).trans (centerAlgEquiv eA))

omit [Fintype ι] [DecidableEq ι] in
/-- The centre identification is the restriction of the scalar extension isomorphism. -/
theorem liftedFixedCenterEquiv_tmul (z : Subalgebra.center F (LiftedTwistedFixed σ δ)) :
    (1 : E) ⊗ₜ[F] (liftedFixedCenterEquiv hσ δ x a ha hx eA z : MatrixProduct K d) =
      liftedFixedScalarEquiv hσ δ x a ha eA ((1 : E) ⊗ₜ[F] (z : LiftedTwistedFixed σ δ)) := by
  rw [liftedFixedScalarEquiv_tmul]
  have h := cyclicAssociatedCenterEquiv_tmul hσ δ x a ha hx (centerAlgEquiv ULift.algEquiv z)
  rw [centerAlgEquiv_apply_val] at h
  change _ = Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) eA
    (cyclicAssociatedCentralizerEquiv hσ δ x a ha
      (1 ⊗ₜ[F] (ULift.algEquiv (R := F) (z : LiftedTwistedFixed σ δ))))
  rw [← h]
  rfl

/-- The simple factor of `T` paired with `M_{dᵢ}(Kᵢ)`. -/
abbrev TwistedFixedFactor (i : ι) : Type v :=
  PairedFactor (liftedFixedCenterEquiv hσ δ x a ha hx eA) i

variable [∀ i, FiniteDimensional F (K i)]

theorem finrank_twistedFixedFactor (i : ι) :
    finrank (K i) (TwistedFixedFactor hσ δ x a ha hx eA i) = d i ^ 2 :=
  finrank_pairedFactor _ (liftedFixedScalarEquiv hσ δ x a ha eA)
    (liftedFixedCenterEquiv_tmul hσ δ x a ha hx eA) i

variable [∀ i, NeZero (d i)]

instance finiteDimensional_twistedFixedFactor (i : ι) :
    FiniteDimensional (K i) (TwistedFixedFactor hσ δ x a ha hx eA i) :=
  Module.finite_of_finrank_pos (by
    rw [finrank_twistedFixedFactor]
    exact pow_pos (NeZero.pos _) 2)

instance isCentral_twistedFixedFactor (i : ι) :
    Algebra.IsCentral (K i) (TwistedFixedFactor hσ δ x a ha hx eA i) :=
  isCentral_pairedFactor _ i

instance isSimpleRing_twistedFixedFactor (i : ι) :
    IsSimpleRing (TwistedFixedFactor hσ δ x a ha hx eA i) :=
  isSimpleRing_pairedFactor _ (liftedFixedScalarEquiv hσ δ x a ha eA)
    (liftedFixedCenterEquiv_tmul hσ δ x a ha hx eA) i

/-- The paired factor has reduced degree `dᵢ`. -/
theorem reducedDegree_twistedFixedFactor (i : ι) :
    CentralSimple.reducedDegree (K i) (TwistedFixedFactor hσ δ x a ha hx eA i) = d i := by
  have h := (CentralSimple.finiteGaloisSplittingChart_spec (K i)
    (TwistedFixedFactor hσ δ x a ha hx eA i)).2
  rw [finrank_twistedFixedFactor, sq] at h
  exact (Nat.mul_self_inj.mp h).symm

/-- Over nonarchimedean local fields `Kᵢ`, one field of degree `dᵢ` over `Kᵢ` embeds in both
`M_{dᵢ}(Kᵢ)` and the paired factor of the twisted fixed algebra. -/
theorem exists_common_subfield_twistedFixedFactor (i : ι) [ValuativeRel (K i)]
    [TopologicalSpace (K i)] [IsNonarchimedeanLocalField (K i)] :
    ∃ (T : Type v) (_ : Field T) (_ : Algebra (K i) T),
      finrank (K i) T = d i ∧ Nonempty (T →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i)) ∧
        Nonempty (T →ₐ[K i] TwistedFixedFactor hσ δ x a ha hx eA i) :=
  exists_common_subfield_pairedFactor _ (liftedFixedScalarEquiv hσ δ x a ha eA)
    (liftedFixedCenterEquiv_tmul hσ δ x a ha hx eA) i

end Langlands.BaseChange
