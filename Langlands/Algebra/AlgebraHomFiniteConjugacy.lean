import Langlands.Algebra.SemisimpleModuleFiniteTypes
import Langlands.Algebra.SemisimpleScalarExtensionProof
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Finitely many unit conjugacy classes of algebra homomorphisms -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Algebra

open Module _root_.Algebra.TensorProduct

universe u v w

section TensorSemisimplicity

variable (F : Type u) [Field F] [CharZero F] (C : Type v) [CommRing C]
  [Algebra F C] [FiniteDimensional F C] [IsReduced C]
  (A : Type w) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]

/-- Scalar extension of a semisimple algebra to a finite commutative reduced
algebra over a characteristic-zero field is semisimple. -/
theorem isSemisimpleRing_tensor_of_finiteReduced : IsSemisimpleRing (C ⊗[F] A) := by
  classical
  have : IsArtinianRing C := IsArtinianRing.of_finite F C
  let I := MaximalSpectrum C
  let : Fintype I := Fintype.ofFinite I
  let K (i : I) := C ⧸ i.asIdeal
  let (i : I) : Field (K i) := Ideal.Quotient.field i.asIdeal
  have (i : I) : FiniteDimensional F (K i) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom F C (K i)).toLinearMap
      Ideal.Quotient.mk_surjective
  let e : C ≃ₐ[F] (∀ i, K i) := (IsArtinianRing.equivPi C).restrictScalars F
  let s : C ⊗[F] A ≃ₐ[F] (∀ i, K i ⊗[F] A) :=
    (congr e (.refl : A ≃ₐ[F] A)).trans <|
      (_root_.Algebra.TensorProduct.comm F (∀ i, K i) A).trans <| (piRight F F A K).trans <|
        AlgEquiv.piCongrRight fun i => _root_.Algebra.TensorProduct.comm F A (K i)
  have (i : I) : IsSemisimpleRing (K i ⊗[F] A) :=
    semisimpleScalarExtension F (K i) A inferInstance (Or.inl inferInstance)
  exact s.symm.toRingEquiv.isSemisimpleRing

end TensorSemisimplicity

section TwistedRegularModule

variable {F : Type u} [Field F] {C : Type v} [CommRing C] [Algebra F C]
  {A : Type w} [Ring A] [Algebra F A]

private def rightMulRepresentation (f : C →ₐ[F] A) : C →ₐ[F] Module.End F A where
  toFun c := LinearMap.mulRight F (f c)
  map_one' := by ext x; simp
  map_mul' c d := by
    ext x
    rw [mul_comm c d]
    simp [mul_assoc]
  map_zero' := by ext x; simp
  map_add' c d := by ext x; simp [mul_add]
  commutes' k := by
    ext x
    simp only [AlgHom.commutes, LinearMap.mulRight_apply, Module.algebraMap_end_apply]
    rw [Algebra.smul_def, Algebra.commutes]

private def regularRepresentation (f : C →ₐ[F] A) : C ⊗[F] A →ₐ[F] Module.End F A :=
  lift (rightMulRepresentation f) (Algebra.lmul F A)
    (fun c a => (LinearMap.commute_mulLeft_right a (f c)).symm)

@[nolint unusedArguments]
private def Twisted (_f : C →ₐ[F] A) : Type w := A

namespace Twisted

variable (f : C →ₐ[F] A)

instance : AddCommGroup (Twisted f) := inferInstanceAs (AddCommGroup A)
instance : Module F (Twisted f) := inferInstanceAs (Module F A)
instance [FiniteDimensional F A] : FiniteDimensional F (Twisted f) :=
  inferInstanceAs (FiniteDimensional F A)
instance : Module (C ⊗[F] A) (Twisted f) := Module.compHom A (regularRepresentation f).toRingHom

private def value (x : Twisted f) : A := x
private def ofValue (x : A) : Twisted f := x

private theorem value_ofValue (x : A) : value f (ofValue f x) = x := rfl
private theorem ofValue_value (x : Twisted f) : ofValue f (value f x) = x := rfl

private theorem smul_def (r : C ⊗[F] A) (x : Twisted f) :
    (r • x : Twisted f) = (regularRepresentation f r) (x : A) := rfl

private theorem tmul_smul (c : C) (a : A) (x : Twisted f) :
    ((c ⊗ₜ[F] a) • x : Twisted f) = ofValue f (a * value f x * f c) := by
  change (regularRepresentation f (c ⊗ₜ[F] a)) (value f x) = a * value f x * f c
  simp [regularRepresentation, rightMulRepresentation, Module.End.mul_apply]

instance : IsScalarTower F (C ⊗[F] A) (Twisted f) where
  smul_assoc k r x := by
    rw [smul_def, smul_def, map_smul]
    rfl

private theorem conjugate_of_linearEquiv {f g : C →ₐ[F] A}
    (L : Twisted f ≃ₗ[C ⊗[F] A] Twisted g) :
    ∃ u : Aˣ, ∀ c, f c = (u : A) * g c * ((u⁻¹ : Aˣ) : A) := by
  let a := value g (L (ofValue f 1))
  let b := value f (L.symm (ofValue g 1))
  have ha (x : Twisted f) : value g (L x) = value f x * a := by
    have h := congrArg (value g) (L.map_smul ((1 : C) ⊗ₜ[F] value f x) (ofValue f 1))
    simpa only [tmul_smul, value_ofValue, map_one, mul_one, ofValue_value] using h
  have hb (x : Twisted g) : value f (L.symm x) = value g x * b := by
    have h := congrArg (value f) (L.symm.map_smul ((1 : C) ⊗ₜ[F] value g x) (ofValue g 1))
    simpa only [tmul_smul, value_ofValue, map_one, mul_one, ofValue_value] using h
  have hab : a * b = 1 := by
    rw [← hb (L (ofValue f 1)), L.symm_apply_apply, value_ofValue]
  have hba : b * a = 1 := by
    rw [← ha (L.symm (ofValue g 1)), L.apply_symm_apply, value_ofValue]
  let u : Aˣ := ⟨a, b, hab, hba⟩
  refine ⟨u, fun c => ?_⟩
  have h := congrArg (value g) (L.map_smul (c ⊗ₜ[F] (1 : A)) (ofValue f 1))
  have hf : value g (L (ofValue f (f c))) = a * g c := by
    simpa only [tmul_smul, value_ofValue, one_mul] using h
  rw [ha, value_ofValue] at hf
  change f c = a * g c * b
  rw [← hf, mul_assoc, hab, mul_one]

end Twisted

end TwistedRegularModule

/-- If the tensor algebra is semisimple, algebra homomorphisms from a fixed
commutative algebra to a finite-dimensional algebra have finitely many
conjugacy classes under the units of the target. -/
def AlgebraHomFiniteConjugacyStatement : Prop :=
  ∀ (F : Type u) [Field F] (C : Type v) [CommRing C] [Algebra F C]
    (A : Type w) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [IsSemisimpleRing (C ⊗[F] A)],
    ∃ S : Finset (C →ₐ[F] A), ∀ f : C →ₐ[F] A, ∃ g ∈ S, ∃ u : Aˣ,
      ∀ c : C, f c = (u : A) * g c * ((u⁻¹ : Aˣ) : A)

theorem algebraHomFiniteConjugacy : AlgebraHomFiniteConjugacyStatement.{u, v, w} := by
  classical
  intro F _ C _ _ A _ _ _ _
  let R := C ⊗[F] A
  obtain ⟨k, S, _, hS⟩ := semisimpleModuleFiniteTypes.{u, max v w, w} F R
  let I := Σ n : Fin (finrank F A + 1), Fin n.val → Fin k
  let M (i : I) := ∀ j : Fin i.1.val, S (i.2 j)
  have classify (f : C →ₐ[F] A) : ∃ i : I, Nonempty (Twisted f ≃ₗ[R] M i) := by
    obtain ⟨n, hn, s, e⟩ := hS (Twisted f)
    exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, s⟩, e⟩
  choose i hi using classify
  let J := Set.range i
  let : Fintype J := Fintype.ofFinite J
  let rep (j : J) : C →ₐ[F] A := j.property.choose
  have hRep (j : J) : i (rep j) = j.val := j.property.choose_spec
  refine ⟨Finset.univ.image rep, fun f => ?_⟩
  let j : J := ⟨i f, ⟨f, rfl⟩⟩
  have h := hi (rep j)
  rw [hRep j] at h
  refine ⟨rep j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
  exact Twisted.conjugate_of_linearEquiv ((hi f).some.trans h.some.symm)

end Langlands.Algebra
