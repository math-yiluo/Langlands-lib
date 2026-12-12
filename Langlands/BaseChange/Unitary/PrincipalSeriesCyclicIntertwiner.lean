import Langlands.BaseChange.Unitary.SimilitudeCyclicBorelAction

/-! # The canonical action of a cyclic generator on unramified principal series

See `PrincipalSeriesCyclicIntertwiner.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Group.RelativeWeyl MeasureTheory
open scoped NNReal

universe u

namespace Langlands.BaseChange.Unitary

namespace PrincipalSeries

section Continuous

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem continuous_mulAut_pow {θ : MulAut G} (hc : Continuous θ) (k : ℕ) :
    Continuous ⇑(θ ^ k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    rw [pow_succ']
    exact hc.comp ih

/-- The inverse of a continuous automorphism of finite order is continuous. -/
theorem continuous_symm_of_pow_eq_one {θ : MulAut G} (hc : Continuous θ) {d : ℕ} (hd : 0 < d)
    (hθ : θ ^ d = 1) : Continuous θ.symm := by
  have h : θ * θ ^ (d - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hd, hθ]
  have h' : θ ^ (d - 1) = θ⁻¹ := eq_inv_of_mul_eq_one_right h
  have h2 := continuous_mulAut_pow hc (d - 1)
  rw [h'] at h2
  exact h2

/-- The restriction of a homeomorphic automorphism to a preserved subgroup. -/
def restrictContinuousMulEquiv (θ : MulAut G) (hc : Continuous θ) (hc' : Continuous θ.symm)
    (U : Subgroup G) (hU : ∀ x, θ x ∈ U ↔ x ∈ U) : U ≃ₜ* U where
  toMulEquiv := restrictMulAut θ U hU
  continuous_toFun := (hc.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hc'.comp continuous_subtype_val).subtype_mk _

end Continuous

section Modulus

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- A homeomorphic automorphism preserving a closed subgroup `U` and a subgroup `M` normalizing
it preserves the Haar modulus of the conjugation action of `M` on `U`. -/
theorem closedRestrictCharacter_map (θ : MulAut G) (hc : Continuous θ)
    (hc' : Continuous θ.symm) (U : Subgroup G) (hU : IsClosed (U : Set G))
    (hθU : ∀ x, θ x ∈ U ↔ x ∈ U) (M : Subgroup G)
    (hMU : M ≤ Subgroup.normalizer (U : Set G)) (hθM : ∀ x, θ x ∈ M ↔ x ∈ M) (m : M) :
    HaarModulus.closedRestrictCharacter U hU M hMU ⟨θ m, (hθM m).mpr m.2⟩ =
      HaarModulus.closedRestrictCharacter U hU M hMU m := by
  let := hU.locallyCompactSpace
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  let e := restrictContinuousMulEquiv θ hc hc' U hθU
  have he : HaarModulus.normalizerConj U ⟨θ m, hMU ((hθM m).mpr m.2)⟩ =
      e.symm.trans ((HaarModulus.normalizerConj U ⟨m, hMU m.2⟩).trans e) := by
    ext u
    change (θ m : G) * u * (θ m : G)⁻¹ = θ ((m : G) * θ.symm u * (m : G)⁻¹)
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  apply Units.ext
  change mulEquivHaarChar (HaarModulus.normalizerConj U ⟨θ m, hMU ((hθM m).mpr m.2)⟩) =
    mulEquivHaarChar (HaarModulus.normalizerConj U ⟨m, hMU m.2⟩)
  rw [he, mulEquivHaarChar_trans, mulEquivHaarChar_trans, mulEquivHaarChar_symm,
    mul_comm (mulEquivHaarChar (HaarModulus.normalizerConj U _)),
    inv_mul_cancel_left₀ (mulEquivHaarChar_pos e).ne']

end Modulus

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {B : BorelData G}

/-- A homeomorphic automorphism preserving the torus and the radical preserves the
half-modulus. -/
theorem halfModulus_map (θ : MulAut G) (hc : Continuous θ) (hc' : Continuous θ.symm)
    (hU : ∀ x, θ x ∈ B.borel.U ↔ x ∈ B.borel.U) (hM : ∀ x, θ x ∈ B.borel.M ↔ x ∈ B.borel.M)
    (m : B.borel.M) :
    B.borel.halfModulus ⟨θ m, (hM m).mpr m.2⟩ = B.borel.halfModulus m := by
  have h := closedRestrictCharacter_map θ hc hc' B.borel.U B.borel.closed_U hU B.borel.M
    B.borel.normalizes hM m
  change Jacquet.complexCharacter (Jacquet.positiveHalfCharacter
      (HaarModulus.closedRestrictCharacter B.borel.U B.borel.closed_U B.borel.M
        B.borel.normalizes)) ⟨θ m, (hM m).mpr m.2⟩ =
    Jacquet.complexCharacter (Jacquet.positiveHalfCharacter
      (HaarModulus.closedRestrictCharacter B.borel.U B.borel.closed_U B.borel.M
        B.borel.normalizes)) m
  unfold Jacquet.complexCharacter Jacquet.positiveHalfCharacter
  simp only [MonoidHom.comp_apply, h]

section Transport

variable (φ : MulAut G) (hφ : Continuous φ) (hU : ∀ x, φ x ∈ B.borel.U ↔ x ∈ B.borel.U)
  (hM : ∀ x, φ x ∈ B.borel.M ↔ x ∈ B.borel.M) (χ : B.UnramifiedCharacter)
  (hδ : ∀ m : B.borel.M, B.borel.halfModulus ⟨φ m, (hM m).mpr m.2⟩ = B.borel.halfModulus m)
  (hχ : ∀ m : B.borel.M, χ.toMonoidHom ⟨φ m, (hM m).mpr m.2⟩ = χ.toMonoidHom m)

/-- Precomposition of a principal-series function with an automorphism preserving the
radical, the torus, the half-modulus and the inducing character. -/
def transportFunction (f : B.principalSeries χ) : B.principalSeries χ :=
  B.trivialRadical.normalizedFunctionOf χ.smoothCharacter.toSmoothRep
    (fun g => B.eval χ f (φ g))
    (by
      intro u m g
      have h := B.trivialRadical.normalizedInductionFunctor_covariant
        χ.smoothCharacter.toSmoothRep f ⟨φ u, (hU u).mpr u.2⟩ ⟨φ m, (hM m).mpr m.2⟩ (φ g)
      show B.eval χ f (φ ((u : G) * m * g)) = _
      rw [map_mul, map_mul]
      refine h.trans ?_
      change ((1 : ℂ) * (B.borel.halfModulus ⟨φ m, (hM m).mpr m.2⟩ : ℂ)) •
          ((χ.toMonoidHom ⟨φ m, (hM m).mpr m.2⟩ : ℂ) • B.eval χ f (φ g)) =
        ((1 : ℂ) * (B.borel.halfModulus m : ℂ)) • ((χ.toMonoidHom m : ℂ) • B.eval χ f (φ g))
      rw [hδ, hχ])
    ((Classical.choose (B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
      χ.smoothCharacter.toSmoothRep f)).comap φ.toMonoidHom hφ)
    (fun k g => by
      show B.eval χ f (φ (g * k)) = B.eval χ f (φ g)
      rw [map_mul]
      exact Classical.choose_spec (B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
        χ.smoothCharacter.toSmoothRep f) ⟨φ k, k.2⟩ (φ g))

@[simp] theorem eval_transportFunction (f : B.principalSeries χ) (g : G) :
    B.eval χ (transportFunction φ hφ hU hM χ hδ hχ f) g = B.eval χ f (φ g) :=
  rfl

theorem principalSeries_ext {f f' : B.principalSeries χ} (h : ∀ g, B.eval χ f g = B.eval χ f' g) :
    f = f' :=
  Subtype.ext (Subtype.ext (funext h))

end Transport

section Canonical

variable (σ : CyclicBorelAction B) (hc : Continuous σ.automorphism) (χ : B.UnramifiedCharacter)
  (hχ : ∀ t, χ.toMonoidHom (σ.torusAutomorphism t) = χ.toMonoidHom t)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
include hc in
theorem continuous_automorphism_symm : Continuous σ.automorphism.symm :=
  continuous_symm_of_pow_eq_one hc σ.degree_pos σ.period

include hc in
theorem halfModulus_symm (m : B.borel.M) :
    B.borel.halfModulus ⟨σ.automorphism.symm m,
      (symm_mem_iff_of_mem_iff σ.preserves_torus m).mpr m.2⟩ = B.borel.halfModulus m :=
  halfModulus_map σ.automorphism.symm (continuous_automorphism_symm σ hc)
    (by simpa using hc) (symm_mem_iff_of_mem_iff σ.preserves_radical)
    (symm_mem_iff_of_mem_iff σ.preserves_torus) m

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
include hχ in
theorem character_symm (m : B.borel.M) :
    χ.toMonoidHom ⟨σ.automorphism.symm m,
      (symm_mem_iff_of_mem_iff σ.preserves_torus m).mpr m.2⟩ = χ.toMonoidHom m := by
  have h := hχ ⟨σ.automorphism.symm m, (symm_mem_iff_of_mem_iff σ.preserves_torus m).mpr m.2⟩
  have he : σ.torusAutomorphism ⟨σ.automorphism.symm m,
      (symm_mem_iff_of_mem_iff σ.preserves_torus m).mpr m.2⟩ = m :=
    Subtype.ext (MulEquiv.apply_symm_apply _ _)
  rw [he] at h
  exact h.symm

/-- The linear automorphism `f ↦ f ∘ σ⁻¹` of the principal series of an invariant
character. -/
def canonicalLinearEquiv : B.principalSeries χ ≃ₗ[ℂ] B.principalSeries χ where
  toFun := transportFunction σ.automorphism.symm (continuous_automorphism_symm σ hc)
    (symm_mem_iff_of_mem_iff σ.preserves_radical) (symm_mem_iff_of_mem_iff σ.preserves_torus) χ
    (halfModulus_symm σ hc) (character_symm σ χ hχ)
  invFun := transportFunction σ.automorphism hc σ.preserves_radical σ.preserves_torus χ
    (halfModulus_map σ.automorphism hc (continuous_automorphism_symm σ hc)
      σ.preserves_radical σ.preserves_torus) hχ
  map_add' _ _ := principalSeries_ext χ fun _ => rfl
  map_smul' _ _ := principalSeries_ext χ fun _ => rfl
  left_inv f := principalSeries_ext χ fun g => by
    change B.eval χ f (σ.automorphism.symm (σ.automorphism g)) = B.eval χ f g
    rw [MulEquiv.symm_apply_apply]
  right_inv f := principalSeries_ext χ fun g => by
    change B.eval χ f (σ.automorphism (σ.automorphism.symm g)) = B.eval χ f g
    rw [MulEquiv.apply_symm_apply]

theorem eval_canonicalLinearEquiv (f : B.principalSeries χ) (g : G) :
    B.eval χ (canonicalLinearEquiv σ hc χ hχ f) g = B.eval χ f (σ.automorphism.symm g) :=
  rfl

theorem canonicalLinearEquiv_pow_apply (k : ℕ) (f : B.principalSeries χ) (x : G) :
    B.eval χ (((canonicalLinearEquiv σ hc χ hχ).toLinearMap ^ k) f) x =
      B.eval χ f ((σ.automorphism.symm ^ k) x) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', MulAut.mul_apply]
    rfl

/-- The canonical action of the generator on the principal series of an invariant character:
`(A f)(g) = f(σ⁻¹ g)`. -/
def canonicalIntertwiner : σ.Intertwiner (B.principalSeries χ) where
  equiv := Representation.Equiv.mk (canonicalLinearEquiv σ hc χ hχ) fun g => by
    refine LinearMap.ext fun f => principalSeries_ext χ fun x => ?_
    change B.eval χ f (σ.automorphism.symm x * g) =
      B.eval χ f (σ.automorphism.symm (x * σ.automorphism g))
    rw [map_mul, MulEquiv.symm_apply_apply]
  period := by
    have hpow : σ.automorphism.symm ^ σ.degree = 1 := by
      rw [show σ.automorphism.symm = σ.automorphism⁻¹ from rfl, inv_pow, σ.period, inv_one]
    refine LinearMap.ext fun f => principalSeries_ext χ fun x => ?_
    change B.eval χ (((canonicalLinearEquiv σ hc χ hχ).toLinearMap ^ σ.degree) f) x =
      B.eval χ f x
    rw [canonicalLinearEquiv_pow_apply, hpow]
    rfl

theorem canonicalIntertwiner_isCanonical : σ.IsCanonical (canonicalIntertwiner σ hc χ hχ) :=
  fun _ _ => rfl

/-- Under the decomposition `G = U M K`, the canonical action fixes the spherical vectors. -/
theorem canonicalIntertwiner_spherical
    (hIw : ∀ g : G, ∃ u ∈ B.borel.U, ∃ m ∈ B.borel.M, ∃ k ∈ B.level.subgroup, g = u * m * k)
    (f : B.principalSeries χ) (hf : B.IsStandardSphericalVector χ f) :
    (canonicalIntertwiner σ hc χ hχ).equiv f = f := by
  have hK (y : G) (k : G) (hk : k ∈ B.level.subgroup) : B.eval χ f (y * k) = B.eval χ f y :=
    congrArg (fun F => B.eval χ F y) (hf.1 ⟨k, hk⟩)
  refine principalSeries_ext χ fun x => ?_
  obtain ⟨u, hu, m, hm, k, hk, rfl⟩ := hIw x
  change B.eval χ f (σ.automorphism.symm (u * m * k)) = B.eval χ f (u * m * k)
  rw [map_mul, hK _ _ ((symm_mem_iff_of_mem_iff σ.preserves_level k).mpr hk), hK _ _ hk,
    map_mul, ← mul_one (σ.automorphism.symm u * σ.automorphism.symm m), ← mul_one (u * m)]
  have h1 := B.trivialRadical.normalizedInductionFunctor_covariant χ.smoothCharacter.toSmoothRep f
    ⟨σ.automorphism.symm u, (symm_mem_iff_of_mem_iff σ.preserves_radical u).mpr hu⟩
    ⟨σ.automorphism.symm m, (symm_mem_iff_of_mem_iff σ.preserves_torus m).mpr hm⟩ 1
  have h2 := B.trivialRadical.normalizedInductionFunctor_covariant χ.smoothCharacter.toSmoothRep f
    ⟨u, hu⟩ ⟨m, hm⟩ 1
  refine h1.trans (Eq.trans ?_ h2.symm)
  change ((1 : ℂ) * (B.borel.halfModulus ⟨σ.automorphism.symm m,
      (symm_mem_iff_of_mem_iff σ.preserves_torus m).mpr hm⟩ : ℂ)) •
      ((χ.toMonoidHom ⟨σ.automorphism.symm m,
        (symm_mem_iff_of_mem_iff σ.preserves_torus m).mpr hm⟩ : ℂ) • B.eval χ f 1) =
    ((1 : ℂ) * (B.borel.halfModulus ⟨m, hm⟩ : ℂ)) •
      ((χ.toMonoidHom ⟨m, hm⟩ : ℂ) • B.eval χ f 1)
  rw [halfModulus_symm σ hc ⟨m, hm⟩, character_symm σ χ hχ ⟨m, hm⟩]

end Canonical

end PrincipalSeries

end Langlands.BaseChange.Unitary
