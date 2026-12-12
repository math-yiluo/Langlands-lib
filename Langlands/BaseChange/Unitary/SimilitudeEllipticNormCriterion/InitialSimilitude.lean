import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.UnramifiedNorms

/-! # Tensor units with a prescribed similitude multiplier -/

noncomputable section

set_option autoImplicit false

open Additive Langlands.ClassFieldTheory.Local Langlands.LocalClassField
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F)
  {A : Type*} [CommRing A] [Algebra F A] (τ : A ≃ₐ[F] A)

/-- Tensor units of a given scalar multiplier can be assembled componentwise. -/
theorem exists_mul_conj_eq_tmul_of_components (c : E.Lˣ)
    (h : ∀ i : E.I, ∃ y : (A ⊗[F] E.B i)ˣ,
      (y : A ⊗[F] E.B i) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : E.B i ≃ₐ[F] E.B i) y =
        1 ⊗ₜ[F] (c : E.L) i) :
    ∃ x : (A ⊗[F] E.L)ˣ,
      (x : A ⊗[F] E.L) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : E.L ≃ₐ[F] E.L) x =
        1 ⊗ₜ[F] (c : E.L) := by
  classical
  let : Fintype E.I := Fintype.ofFinite E.I
  choose y hy using h
  let e := Algebra.TensorProduct.piRight F A A E.B
  let y' : (∀ i, A ⊗[F] E.B i)ˣ := MulEquiv.piUnits.symm y
  let x := Units.map e.symm.toMonoidHom y'
  have hx (i : E.I) : e (x : A ⊗[F] E.L) i = (y i : A ⊗[F] E.B i) := by
    change e (e.symm (y' : ∀ i, A ⊗[F] E.B i)) i = _
    rw [e.apply_symm_apply]
    exact congrArg (fun z : ∀ i, (A ⊗[F] E.B i)ˣ => (z i : A ⊗[F] E.B i))
      (MulEquiv.piUnits.apply_symm_apply y)
  let T := Algebra.TensorProduct.congr τ (AlgEquiv.refl : E.L ≃ₐ[F] E.L)
  let Ti (i : E.I) := Algebra.TensorProduct.congr τ (AlgEquiv.refl : E.B i ≃ₐ[F] E.B i)
  have ht (z : A ⊗[F] E.L) (i : E.I) : e (T z) i = Ti i (e z i) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']
  refine ⟨x, e.injective (funext fun i => ?_)⟩
  change e ((x : A ⊗[F] E.L) * T x) i = e (1 ⊗ₜ[F] (c : E.L)) i
  rw [map_mul, Pi.mul_apply, ht, hx, Algebra.TensorProduct.piRight_tmul]
  exact hy i

/-- At an odd-degree component one can use the given base similitude in that
component, correcting the scalar norm by a power of a chosen norm preimage. -/
theorem exists_mul_conj_eq_tmul_of_odd_component
    (g : Aˣ) (ν : Fˣ) (hg : (g : A) * τ g = algebraMap F A ν)
    (c : E.Lˣ) (hc : Units.map (Algebra.norm F : E.L →* F) c = ν)
    (i : E.I) (hi : Odd (Module.finrank F (E.B i))) :
    ∃ (c' : E.Lˣ) (x : (A ⊗[F] E.L)ˣ),
      (x : A ⊗[F] E.L) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : E.L ≃ₐ[F] E.L) x =
        1 ⊗ₜ[F] (c' : E.L) ∧ Algebra.norm F (c' : E.L) = ν := by
  classical
  let : Fintype E.I := Fintype.ofFinite E.I
  obtain ⟨k, hk⟩ := hi
  let a (j : E.I) : (E.B j)ˣ := if j = i then Units.map (algebraMap F (E.B j)) ν else 1
  let q : E.Lˣ := MulEquiv.piUnits.symm a
  let t : E.Lˣ := (c ^ k)⁻¹
  let c' := q * t ^ 2
  let π (j : E.I) : E.Lˣ →* (E.B j)ˣ := Units.map (Pi.evalRingHom E.B j).toMonoidHom
  have hq (j : E.I) : π j q = a j :=
    congrFun (MulEquiv.piUnits.apply_symm_apply a) j
  have hNq : Units.map (Algebra.norm F : E.L →* F) q = ν ^ Module.finrank F (E.B i) := by
    apply Units.ext
    change Algebra.norm F (q : E.L) = (ν : F) ^ Module.finrank F (E.B i)
    rw [Global.AdelicFunctoriality.norm_pi F E.I E.B]
    have hval (j : E.I) : (q : E.L) j = (a j : E.B j) := congrArg Units.val (hq j)
    simp_rw [hval]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [a, hj])
      (fun hi' => (hi' (Finset.mem_univ _)).elim)]
    simp [a, Algebra.norm_algebraMap]
  refine ⟨c', ?_⟩
  suffices hx : ∃ x : (A ⊗[F] E.L)ˣ,
      (x : A ⊗[F] E.L) * Algebra.TensorProduct.congr τ (AlgEquiv.refl : E.L ≃ₐ[F] E.L) x =
        1 ⊗ₜ[F] (c' : E.L) by
    obtain ⟨x, hx⟩ := hx
    refine ⟨x, hx, ?_⟩
    have hn : Units.map (Algebra.norm F : E.L →* F) c' = ν := by
      rw [show c' = q * (c ^ k)⁻¹ ^ 2 from rfl, map_mul, map_pow, map_inv, map_pow, hc, hNq,
        hk, two_mul, pow_succ, pow_add, pow_two]
      group
    exact congrArg Units.val hn
  apply E.exists_mul_conj_eq_tmul_of_components τ c'
  intro j
  let ρ : E.B j →ₐ[F] (A ⊗[F] E.B j) := Algebra.TensorProduct.includeRight
  let ι : A →ₐ[F] (A ⊗[F] E.B j) := Algebra.TensorProduct.includeLeft
  let T := Algebra.TensorProduct.congr τ (AlgEquiv.refl : E.B j ≃ₐ[F] E.B j)
  have hρ (s : E.B j) : T (ρ s) = ρ s := by simp [T, ρ]
  have hι (s : A) : T (ι s) = ι (τ s) := by simp [T, ι]
  have hcoef : ((c' : E.L) j) = (a j : E.B j) * (π j t : E.B j) ^ 2 := by
    have h : π j c' = a j * (π j t) ^ 2 := by rw [show c' = q * t ^ 2 from rfl, map_mul, map_pow, hq]
    exact congrArg Units.val h
  let s := Units.map ρ.toMonoidHom (π j t)
  by_cases hj : j = i
  · refine ⟨Units.map ι.toMonoidHom g * s, ?_⟩
    change (ι g * ρ (π j t)) * T (ι g * ρ (π j t)) = ρ ((c' : E.L) j)
    rw [map_mul, hι, hρ, mul_mul_mul_comm, ← map_mul, hg, ι.commutes,
      hcoef, map_mul, map_pow, pow_two]
    simp [a, hj]
  · refine ⟨s, ?_⟩
    change ρ (π j t) * T (ρ (π j t)) = ρ ((c' : E.L) j)
    rw [hρ, hcoef, map_mul, map_pow, pow_two]
    simp [a, hj]

end UnramifiedEtaleCoordinates

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

attribute [local instance] baseCoefficientAlgebra

/-- At an even-degree component every scalar unit has a quadratic norm preimage
after extending the base coefficient algebra. -/
theorem exists_component_quadratic_norm (hM : IsField D.base.M) (i : D.extension.I)
    (hi : Even (Module.finrank F (D.extension.B i))) (s : (D.extension.B i)ˣ) :
    ∃ z : (D.extension.B i ⊗[F] D.base.M)ˣ,
      (z : D.extension.B i ⊗[F] D.base.M) * tensorFactorAut (D.extension.B i) D.baseConj z =
        algebraMap (D.extension.B i) (D.extension.B i ⊗[F] D.base.M) s := by
  let B := D.extension.B i
  have hm : normUnits F B s ∈ (Units.map (Algebra.norm F : D.base.M →* F)).range := by
    apply (D.mem_base_norm_range_iff_even hM _).mpr
    rw [D.extension.normalizedUnitOrder_norm_component i]
    obtain ⟨k, hk⟩ := hi
    use (k : ℤ) * normalizedUnitOrder B (ofMul s)
    simp only [B, hk, Nat.cast_add, add_mul]
  obtain ⟨z, hz⟩ := (norm_mem_iff_scalarExtension_of_finite B D.baseConj_cyclic s).mpr hm
  refine ⟨z, ?_⟩
  let : Algebra.FormallyEtale F D.base.M := D.baseConj_cyclic.formallyEtale
  have h := (D.baseConj_cyclic.scalarExtension B).prod_powers_eq_algebraMap_norm
    (z : B ⊗[F] D.base.M)
  rw [Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one, AlgEquiv.one_apply] at h
  rw [h]
  exact congrArg (fun t : Bˣ => algebraMap B (B ⊗[F] D.base.M) (t : B)) hz

/-- When every component degree is even, extend the quadratic norm preimages
to the algebra with adjoint. -/
theorem exists_mul_conj_eq_tmul_of_even_components (hM : IsField D.base.M)
    {A : Type*} [CommRing A] [Algebra F A] (τ : A ≃ₐ[F] A) (ι : D.base.M →ₐ[F] A)
    (hι : ∀ a, τ (ι a) = ι (D.baseConj a))
    (c : D.extension.Lˣ) (he : ∀ i : D.extension.I, Even (Module.finrank F (D.extension.B i))) :
    ∃ x : (A ⊗[F] D.extension.L)ˣ,
      (x : A ⊗[F] D.extension.L) *
        Algebra.TensorProduct.congr τ (AlgEquiv.refl : D.extension.L ≃ₐ[F] D.extension.L) x =
        1 ⊗ₜ[F] (c : D.extension.L) := by
  apply D.extension.exists_mul_conj_eq_tmul_of_components τ c
  intro i
  let B := D.extension.B i
  let s : Bˣ := Units.map (Pi.evalRingHom D.extension.B i).toMonoidHom c
  obtain ⟨z, hz⟩ := D.exists_component_quadratic_norm hM i (he i) s
  let f : B ⊗[F] D.base.M →ₐ[F] (A ⊗[F] B) :=
    (Algebra.TensorProduct.map ι (AlgHom.id F B)).comp (Algebra.TensorProduct.comm F B D.base.M)
  let T := Algebra.TensorProduct.congr τ (AlgEquiv.refl : B ≃ₐ[F] B)
  have hconj (y : B ⊗[F] D.base.M) : T (f y) = f (tensorFactorAut B D.baseConj y) := by
    induction y using TensorProduct.inductionOn with
    | tmul b a =>
      change τ (ι a) ⊗ₜ[F] b = ι (D.baseConj a) ⊗ₜ[F] b
      rw [hι]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  refine ⟨Units.map f.toMonoidHom z, ?_⟩
  change f z * T (f z) = 1 ⊗ₜ[F] (s : B)
  rw [hconj, ← map_mul, hz]
  change ι 1 ⊗ₜ[F] (s : B) = 1 ⊗ₜ[F] (s : B)
  rw [map_one]

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
