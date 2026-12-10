import Langlands.ClassFieldTheory.Global.CofiniteAdelicQuadraticNorm
import Langlands.ClassFieldTheory.Global.QuadraticNormNilpotentSquareRoot

/-! # Cofinite adelic quadratic norm representation in finite algebras -/

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain Filter
open scoped TensorProduct

namespace Langlands.ClassFieldTheory.Global

open Langlands.Global (FiniteAdeles FiniteCompletion)
open Langlands.Global.FiniteAlgebraAdelicCoordinates

universe u

variable {F A D : Type u} [Field F] [NumberField F]
  [CommRing A] [Algebra F A] [CommRing D] [Algebra F D]

theorem evalTensor_coefficientMap (p : Langlands.Global.FinitePlace F) (s : D →ₐ[F] A)
    (z : FiniteAdeles F ⊗[F] D) :
    evalTensor p (Algebra.TensorProduct.map (AlgHom.id (FiniteAdeles F) (FiniteAdeles F)) s z) =
      Algebra.TensorProduct.map (AlgHom.id (FiniteCompletion F p) (FiniteCompletion F p)) s
        (evalTensor p z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem exists_sq_mul_of_quotient_eq (a b : Aˣ)
    (hab : (Ideal.Quotient.mkₐ F (nilradical A)) (a : A) =
      (Ideal.Quotient.mkₐ F (nilradical A)) (b : A)) :
    ∃ r : A, r ^ 2 * (b : A) = (a : A) := by
  let q := Ideal.Quotient.mkₐ F (nilradical A)
  have hnil : IsNilpotent ((a : A) * (↑b⁻¹ : A) - 1) := by
    change (a : A) * (↑b⁻¹ : A) - 1 ∈ nilradical A
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change q ((a : A) * (↑b⁻¹ : A) - 1) = 0
    rw [map_sub, map_mul, map_one, show q a = q b from hab, ← map_mul, Units.mul_inv, map_one,
      sub_self]
  let half := algebraMap F A ((2 : F)⁻¹)
  have hhalf : half + half = 1 := by
    rw [← map_add, ← map_one (algebraMap F A)]
    congr 1
    field_simp
    ring
  obtain ⟨r, hr⟩ := exists_square_one_add_of_nilpotent half hhalf _ hnil
  refine ⟨r, ?_⟩
  rw [hr, add_comm, sub_add_cancel, mul_assoc, Units.inv_mul, mul_one]

/-- A unit of a finite commutative algebra is represented by a quadratic norm
with invertible coefficient at almost every finite place, using one adelic pair. -/
theorem exists_cofinite_adelicQuadraticNorm [Module.Finite F A] (d a : Aˣ) :
    ∃ x y : FiniteAdeles F ⊗[F] A, ∀ᶠ p : Langlands.Global.FinitePlace F in cofinite,
      evalTensor p (x ^ 2 - ((1 : FiniteAdeles F) ⊗ₜ[F] (d : A)) * y ^ 2) =
        (1 : p.adicCompletion F) ⊗ₜ[F] (a : A) := by
  classical
  let : IsArtinianRing A := IsArtinianRing.of_finite F A
  let D := A ⧸ nilradical A
  let q := Ideal.Quotient.mkₐ F (nilradical A)
  let I := MaximalSpectrum A
  let : Fintype I := Fintype.ofFinite I
  let K (i : I) := A ⧸ i.asIdeal
  let : ∀ i : I, Field (K i) := fun i => Ideal.Quotient.field i.asIdeal
  let : ∀ i : I, NumberField (K i) := fun i => NumberField.of_module_finite F (K i)
  let e : D ≃ₐ[F] ∀ i : I, K i := (IsArtinianRing.quotNilradicalEquivPi A).restrictScalars F
  let : Algebra.FormallySmooth F (∀ i : I, K i) := (Algebra.FormallySmooth.pi_iff K).2 (fun i => by
    let : Algebra.FormallyEtale F (K i) := Algebra.FormallyEtale.of_isSeparable F (K i)
    infer_instance)
  let : Algebra.FormallySmooth F D := Algebra.FormallySmooth.of_equiv e.symm
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_lift (nilradical A)
    (IsArtinianRing.isNilpotent_nilradical (R := A)) (AlgHom.id F D)
  let b (z : Aˣ) := Units.map s.toMonoidHom (Units.map q.toMonoidHom z)
  have hb (z : Aˣ) : q (b z : A) = q (z : A) := AlgHom.congr_fun hs (q z)
  obtain ⟨r, hr⟩ := exists_sq_mul_of_quotient_eq a (b a) (hb a).symm
  obtain ⟨t, ht⟩ := exists_sq_mul_of_quotient_eq (b d) d (hb d)
  let κ (i : I) : D →ₐ[F] K i := (Pi.evalAlgHom F K i).comp e.toAlgHom
  let u (z : Aˣ) (i : I) := Units.map (κ i).toMonoidHom (Units.map q.toMonoidHom z)
  choose x y hxy using fun i : I =>
    exists_cofinite_adelicQuadraticNorm_of_field (F := F) (u d i : K i) (u d i).ne_zero (u a i)
  let R := FiniteAdeles F
  let f (S : Type u) [CommRing S] [Algebra F S] : S ⊗[F] D ≃ₐ[S] ∀ i : I, S ⊗[F] K i :=
    (Algebra.TensorProduct.congr AlgEquiv.refl e).trans (Algebra.TensorProduct.piRight F S S K)
  have hdiag (S : Type u) [CommRing S] [Algebra F S] (z : D) (i : I) :
      f S ((1 : S) ⊗ₜ[F] z) i = (1 : S) ⊗ₜ[F] κ i z := rfl
  have heval (p : Langlands.Global.FinitePlace F) (z : R ⊗[F] D) (i : I) :
      f (FiniteCompletion F p) (evalTensor p z) i = evalTensor p (f R z i) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  let j : R ⊗[F] D →ₐ[R] R ⊗[F] A := Algebra.TensorProduct.map (AlgHom.id R R) s
  refine ⟨((1 : R) ⊗ₜ[F] r) * j ((f R).symm x),
    ((1 : R) ⊗ₜ[F] r) * ((1 : R) ⊗ₜ[F] t) * j ((f R).symm y),
    (eventually_all.mpr hxy).mono fun p hp => ?_⟩
  let S := FiniteCompletion F p
  have hnorm : evalTensor p ((f R).symm x ^ 2 -
      ((1 : R) ⊗ₜ[F] q (d : A)) * (f R).symm y ^ 2) = (1 : S) ⊗ₜ[F] q (a : A) := by
    apply (f S).injective
    funext i
    rw [heval, map_sub, map_pow, map_mul, map_pow, (f R).apply_symm_apply, (f R).apply_symm_apply]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, hdiag]
    exact hp i
  let jₚ : S ⊗[F] D →ₐ[S] S ⊗[F] A := Algebra.TensorProduct.map (AlgHom.id S S) s
  let ι : A →ₐ[F] S ⊗[F] A := Algebra.TensorProduct.includeRight
  have hj (z : R ⊗[F] D) : evalTensor p (j z) = jₚ (evalTensor p z) :=
    evalTensor_coefficientMap p s z
  have hnorm' : evalTensor p (j ((f R).symm x)) ^ 2 -
      ι (b d : A) * evalTensor p (j ((f R).symm y)) ^ 2 = ι (b a : A) := by
    rw [hj, hj]
    have h := congrArg jₚ hnorm
    simp only [map_sub, map_mul, map_pow] at h
    exact h
  have hd : ι t ^ 2 * ι d = ι (b d : A) := by
    rw [← map_pow, ← map_mul, ht]
  have ha : ι r ^ 2 * ι (b a : A) = ι a := by
    rw [← map_pow, ← map_mul, hr]
  simp only [map_sub, map_mul, map_pow]
  change (ι r * evalTensor p (j ((f R).symm x))) ^ 2 -
    ι d * (ι r * ι t * evalTensor p (j ((f R).symm y))) ^ 2 = ι a
  calc
    _ = ι r ^ 2 * (evalTensor p (j ((f R).symm x)) ^ 2 -
      ι (b d : A) * evalTensor p (j ((f R).symm y)) ^ 2) := by rw [← hd]; ring
    _ = _ := by
      change ι r ^ 2 * _ = _
      rw [hnorm']
      exact ha

/-- A chosen pair of finite adelic tensors representing a unit almost everywhere. -/
def cofiniteAdelicQuadraticNormAlgebraLift [Module.Finite F A] (d a : Aˣ) :
    (FiniteAdeles F ⊗[F] A) × (FiniteAdeles F ⊗[F] A) :=
  let h := exists_cofinite_adelicQuadraticNorm (F := F) d a
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

theorem cofiniteAdelicQuadraticNormAlgebraLift_spec [Module.Finite F A] (d a : Aˣ) :
    ∀ᶠ p : Langlands.Global.FinitePlace F in cofinite,
      evalTensor p ((cofiniteAdelicQuadraticNormAlgebraLift d a).1 ^ 2 -
        ((1 : FiniteAdeles F) ⊗ₜ[F] (d : A)) * (cofiniteAdelicQuadraticNormAlgebraLift d a).2 ^ 2) =
        (1 : p.adicCompletion F) ⊗ₜ[F] (a : A) :=
  Classical.choose_spec (Classical.choose_spec (exists_cofinite_adelicQuadraticNorm (F := F) d a))

end Langlands.ClassFieldTheory.Global
