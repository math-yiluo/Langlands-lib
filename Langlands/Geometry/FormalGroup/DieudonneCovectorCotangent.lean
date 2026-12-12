import Langlands.Geometry.FormalGroup.DieudonneCovectorPrimitives
import Mathlib.RingTheory.Ideal.Cotangent

/-! # The augmentation cotangent map of primitive covectors -/

noncomputable section

open Filter

namespace Langlands.WittCovector.Full

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

/-- In a square-zero ideal, Witt covector addition is coordinatewise. -/
theorem coeff_add_of_square_zero {I : Ideal R} (hI : I ^ 2 = ⊥) {x y : Full p R}
    (hx : ∀ i, x.coeff i ∈ I) (hy : ∀ i, y.coeff i ∈ I) (i : ℕ) :
    (x + y).coeff i = x.coeff i + y.coeff i := by
  obtain ⟨n, hn, he⟩ :=
    ((eventually_ge_atTop (i + 1)).and (eventually_addWindow x y i)).exists
  have h := addWindow_stable (p := p) (N := 0) (m := 1) hI
    (by simpa only [zero_max] using hn) (fun j _ => hx j) (fun j _ => hy j)
  have hs := addWindow_succ (p := p) (N := 0) (m := 1) (n := i) hI
    (by omega) (le_refl (i + 1)) (le_refl i) (fun j _ => hx j) (fun j _ => hy j)
  rw [add_def, ← he, h, zero_max, hs]
  simp [addWindow, WittVector.add_coeff_zero]

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p] [Algebra k R]

/-- On a square-zero ideal the scalar action at a coordinate uses only the
zeroth entry of the scalar, with the inverse Frobenius twist of that coordinate. -/
theorem coeff_smul_of_square_zero {I : Ideal R} (hI : I ^ 2 = ⊥) {x : Full p R}
    (hx : ∀ i, x.coeff i ∈ I) (a : WittVector p k) (i : ℕ) :
    (a • x).coeff i =
      x.coeff i * algebraMap k R ((inverseFrobeniusIter p k i a).coeff 0) := by
  obtain ⟨n, hn, he⟩ :=
    ((eventually_ge_atTop (i + 1)).and (eventually_smulWindow a x i)).exists
  have h := smulWindow_stable k (N := 0) (m := 1) hI
    (by simpa only [zero_max] using hn) a (fun j _ => hx j)
  have hs := smulWindow_succ k (N := 0) (m := 1) (n := i) hI
    (by omega) (le_refl (i + 1)) (le_refl i) a (fun j _ => hx j)
  change (smul a x).coeff i = _
  rw [← he, h, zero_max, hs, smulWindow, Nat.sub_self, WittVector.mul_coeff_zero]
  rw [window_coeff, ite_eq_left (Nat.zero_le i), Nat.sub_zero]
  exact congrArg (x.coeff i * ·) (WittVector.map_coeff _ _ _)

end Langlands.WittCovector.Full

namespace Langlands.DieudonneCovectors

open WittCovector.Full

universe v

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (A : Type v) [CommRing A] [Bialgebra k A] [CharP A p]

/-- The augmentation ideal in a coordinate bialgebra. -/
abbrev augmentation : Ideal A := RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom

local notation "I" => augmentation k A

private abbrev quotientSquare : A →ₐ[k] A ⧸ I ^ 2 := Ideal.Quotient.mkₐ k _

local instance quotientSquareCharP : CharP (A ⧸ I ^ 2) p :=
  let _ := (Bialgebra.counitAlgHom k A).kerSquareLift.toRingHom.domain_nontrivial
  charP_of_injective_algebraMap (algebraMap k _).injective p

local instance cotangentWittModule : Module (WittVector p k) (I).Cotangent :=
  Module.compHom (I).Cotangent (WittVector.constantCoeff (p := p))

private theorem coeff_mem_augmentation (x : primitives p k A) (i : ℕ) :
    x.val.coeff i ∈ I :=
  counit_coeff_eq_zero p k x i

private theorem mapped_coeff_mem_cotangentIdeal (x : primitives p k A) (i : ℕ) :
    (WittCovector.Full.map (quotientSquare k A) x.val).coeff i ∈ (I).cotangentIdeal := by
  rw [WittCovector.Full.map_coeff]
  exact Ideal.mk_mem_cotangentIdeal.mpr (coeff_mem_augmentation p k A x i)

/-- The zeroth entry gives a Witt-linear map to the augmentation cotangent
space, where the Witt action factors through the zeroth scalar coordinate. -/
def cotangent : primitives p k A →ₗ[WittVector p k] (I).Cotangent where
  toFun x := (I).toCotangent ⟨x.val.coeff 0, coeff_mem_augmentation p k A x 0⟩
  map_add' x y := by
    apply (I).cotangentToQuotientSquare_injective
    rw [map_add, Ideal.toCotangent_to_quotient_square, Ideal.toCotangent_to_quotient_square,
      Ideal.toCotangent_to_quotient_square]
    change (quotientSquare k A) ((x.val + y.val).coeff 0) =
      (quotientSquare k A) (x.val.coeff 0) + (quotientSquare k A) (y.val.coeff 0)
    simp only [← WittCovector.Full.map_coeff, map_add]
    exact coeff_add_of_square_zero (I).cotangentIdeal_square
      (mapped_coeff_mem_cotangentIdeal p k A x) (mapped_coeff_mem_cotangentIdeal p k A y) 0
  map_smul' a x := by
    let x₀ : I := ⟨x.val.coeff 0, coeff_mem_augmentation p k A x 0⟩
    change (I).toCotangent _ = (a.coeff 0) • (I).toCotangent x₀
    rw [← algebraMap_smul A (a.coeff 0) ((I).toCotangent x₀), ← (I).toCotangent.map_smul]
    apply (I).cotangentToQuotientSquare_injective
    rw [Ideal.toCotangent_to_quotient_square, Ideal.toCotangent_to_quotient_square]
    change (quotientSquare k A) ((a • x.val).coeff 0) =
      (quotientSquare k A) (algebraMap k A (a.coeff 0) * x.val.coeff 0)
    rw [map_mul, AlgHom.commutes, ← WittCovector.Full.map_coeff, map_smul,
      ← WittCovector.Full.map_coeff, coeff_smul_of_square_zero (I).cotangentIdeal_square
        (mapped_coeff_mem_cotangentIdeal p k A x)]
    exact mul_comm _ _

@[simp]
theorem cotangent_apply (x : primitives p k A) :
    cotangent p k A x = (I).toCotangent ⟨x.val.coeff 0, coeff_mem_augmentation p k A x 0⟩ := rfl

/-- Frobenius vanishes after passing to the augmentation modulo its square. -/
theorem cotangent_frobenius (x : primitives p k A) :
    cotangent p k A (frobenius p k A x) = 0 := by
  rw [cotangent_apply, Ideal.toCotangent_eq_zero]
  change (WittCovector.Full.frobenius (k := k) x.val).coeff 0 ∈ I ^ 2
  rw [WittCovector.Full.frobenius_coeff]
  exact Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le
    (Ideal.pow_mem_pow (coeff_mem_augmentation p k A x 0) p)

local instance frobeniusSurjective :
    RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩

/-- The augmentation cotangent map factors through the quotient by Frobenius. -/
def cotangentQuotient : (primitives p k A ⧸ LinearMap.range (frobenius p k A)) →ₗ[WittVector p k]
    (I).Cotangent :=
  (LinearMap.range (frobenius p k A)).liftQ (cotangent p k A) (by
    rintro _ ⟨x, rfl⟩
    exact cotangent_frobenius p k A x)

@[simp]
theorem cotangentQuotient_mk (x : primitives p k A) :
    cotangentQuotient p k A ((LinearMap.range (frobenius p k A)).mkQ x) =
      cotangent p k A x := rfl

private theorem augmentation_le_comap {B : Type v} [CommRing B] [Bialgebra k B]
    (f : A →ₐc[k] B) : I ≤ (augmentation k B).comap f.toAlgHom := by
  intro a ha
  change Bialgebra.counitAlgHom k B (f a) = 0
  change Bialgebra.counitAlgHom k A a = 0 at ha
  exact (CoalgHomClass.counit_comp_apply f a).trans ha

/-- The cotangent map is natural for pullback of coordinate algebras. -/
theorem cotangent_map {B : Type v} [CommRing B] [Bialgebra k B] [CharP B p]
    (f : A →ₐc[k] B) (x : primitives p k A) :
    cotangent p k B (map p k f x) =
      Ideal.mapCotangent I (augmentation k B) f.toAlgHom (augmentation_le_comap k A f)
        (cotangent p k A x) := by
  rw [cotangent_apply, cotangent_apply, Ideal.mapCotangent_toCotangent]
  congr 1

end Langlands.DieudonneCovectors
