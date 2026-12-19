import Langlands.GroupScheme.JordanComponentsStatement
import Langlands.GroupScheme.JordanComponents.SpectralPoint
import Langlands.GroupScheme.JordanComponents.ClosedLift
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Absolute.SemisimplePointMaximalTorusProof
import Langlands.GroupScheme.IdentityComponentPowers

/-! # Jordan components of a rational point in characteristic zero -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

namespace JordanComponents

variable {K : Type u} [Field K]

/-- **The generic point over exponential polynomials.** Let `ζ` be a closed embedding of an
affine group `Z` into `GL_n` and `x ∈ Z(K)`. An invertible matrix `Φ` of exponential
polynomials whose diagonal specializations `Φ(k, k)` are the powers `ζ(x)^k` is the matrix of
a point of `Z` with values in the algebra of exponential polynomials. -/
theorem exists_expPoly_point [CharZero K] {Z : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine Z.X.left] {n : Type} [Fintype n] [DecidableEq n]
    (ζ : MatrixRepresentation Z n) (hζ : IsClosedSubgroup ζ) (x : rationalPoints Z)
    (Φ : Matrix n n (ExpPolyAlgebra K)) (hΦ : IsUnit Φ)
    (hev : ∀ k : ℕ, (expEval K k (k : K)).mapMatrix Φ = (ζ.rationalMatrix x : Matrix n n K) ^ k) :
    ∃ y : Z.affinePoints (CommAlgCat.of K (ExpPolyAlgebra K)),
      (ζ.affineMatrix (CommAlgCat.of K (ExpPolyAlgebra K)) y :
        Matrix n n (ExpPolyAlgebra K)) = Φ := by
  obtain ⟨y, hy⟩ := exists_affinePoint_of_specializations ζ hζ (ExpPolyAlgebra K)
    (fun k : ℕ => expEval K k (k : K)) (fun b hb => eq_zero_of_expEval_diag b hb) hΦ.unit
    (fun k => ⟨x ^ k, by
      rw [map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      exact (hev k).symm⟩)
  exact ⟨y, by rw [hy, IsUnit.unit_spec]⟩

end JordanComponents

open JordanComponents

/-- **Jordan components of a rational point.** Proof of `JordanComponentsStatement`. -/
theorem jordanComponents : JordanComponentsStatement.{u} := by
  intro K _ _ _ G hG g
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  -- A closed embedding `ρ : G ⟶ GL_N` and the Jordan decomposition of `ρ(g)`.
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement K G inferInstance inferInstance
  have : Mono ρ.hom.hom := hρ.mono_overHom
  have hinj := ρ.rationalMatrix_injective
  obtain ⟨S, U, Φ, hSU, hcomm, hU, hΦ, hΦev⟩ :=
    exists_expPoly_matrix (ρ.rationalMatrix g : Matrix (Fin N) (Fin N) K) (Units.isUnit _)
  have hpow : ∀ k : ℕ, (expEval K k (k : K)).mapMatrix Φ =
      (ρ.rationalMatrix g : Matrix (Fin N) (Fin N) K) ^ k := by
    intro k
    rw [hΦev, ← hcomm.mul_pow, hSU]
  -- The generic point `y_G` of `G` with matrix `Φ`.
  obtain ⟨yG, hyG⟩ := exists_expPoly_point ρ hρ g Φ hΦ hpow
  have hpt : ∀ a n : ℕ, (ρ.rationalMatrix (specialize (expEval K a (n : K)) yG) :
      Matrix (Fin N) (Fin N) K) = S ^ a * U ^ n := by
    intro a n
    rw [rationalMatrix_specialize, hyG, hΦev]
  have hpt0 : ∀ a : ℕ, (ρ.rationalMatrix (specialize (expEval K a 0) yG) :
      Matrix (Fin N) (Fin N) K) = S ^ a := by
    intro a
    simpa using hpt a 0
  -- The semisimple part `s`, semisimple in every representation.
  obtain ⟨s, hs, hss⟩ : ∃ s : rationalPoints G,
      (ρ.rationalMatrix s : Matrix (Fin N) (Fin N) K) = S ∧
        ∀ (n : ℕ) (ρ' : MatrixRepresentation G (Fin n)),
          Module.End.IsSemisimple
            (Matrix.toLin' (ρ'.rationalMatrix s : Matrix (Fin n) (Fin n) K)) := by
    refine ⟨specialize (expEval K 1 0) yG, by rw [hpt0, pow_one], fun n ρ' => ?_⟩
    refine isSemisimple_of_expEval_pow
      (ρ'.affineMatrix (CommAlgCat.of K (ExpPolyAlgebra K)) yG :
        Matrix (Fin n) (Fin n) (ExpPolyAlgebra K)) _ fun a => ?_
    have hsa : specialize (expEval K a 0) yG = specialize (expEval K 1 0) yG ^ a := by
      apply hinj
      apply Units.ext
      rw [hpt0, map_pow, Units.val_pow_eq_pow_val, hpt0, pow_one]
    have h := rationalMatrix_specialize ρ' (expEval K a 0) yG
    rw [hsa, map_pow, Units.val_pow_eq_pow_val] at h
    exact h.symm
  -- The unipotent part `u`.
  obtain ⟨u, hu⟩ : ∃ u : rationalPoints G, (ρ.rationalMatrix u : Matrix (Fin N) (Fin N) K) = U :=
    ⟨specialize (expEval K 0 ((1 : ℕ) : K)) yG, by rw [hpt, pow_zero, pow_one, one_mul]⟩
  refine ⟨s, u, ?_, ?_, ?_, ?_⟩
  · apply hinj
    apply Units.ext
    rw [map_mul, Units.val_mul, hs, hu, hSU]
  · apply hinj
    apply Units.ext
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hs, hu, hcomm.eq]
  · obtain ⟨T, i, t, hT, ht⟩ := semisimplePointMaximalTorus K G s hss
    exact ⟨T, i, hT.1, MonoidHom.mem_range.mpr ⟨t, (rationalPoints.map_apply i t).trans ht⟩⟩
  · intro H j hj hH hg
    let : Smooth H.X.hom := hH
    let : IsClosedImmersion j.hom.hom.left := hj
    have : IsAffineHom H.X.hom := by
      have h : IsAffineHom (j.hom.hom.left ≫ G.X.hom) := inferInstance
      simpa only [Over.w] using h
    obtain ⟨gH, hgH⟩ := MonoidHom.mem_range.mp hg
    have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    have hmap : ∀ (x : rationalPoints H) (y : rationalPoints G),
        ((ρ.restrict j).rationalMatrix x : Matrix (Fin N) (Fin N) K) = ρ.rationalMatrix y →
          rationalPoints.map j x = y := by
      intro x y h
      apply hinj
      apply Units.ext
      rw [rationalPoints.map_apply, ← rationalMatrix_restrict]
      exact h
    -- The generic point `y_H` of `H` with matrix `Φ`.
    have hgH' : ((ρ.restrict j).rationalMatrix gH : Matrix (Fin N) (Fin N) K) =
        ρ.rationalMatrix g := by
      rw [rationalMatrix_restrict, ← hgH]
      rfl
    obtain ⟨yH, hyH⟩ := exists_expPoly_point (ρ.restrict j)
      (isClosedSubgroup_restrict ρ hρ j hj) gH Φ hΦ fun k => by rw [hgH']; exact hpow k
    have hptH : ∀ a n : ℕ, ((ρ.restrict j).rationalMatrix (specialize (expEval K a (n : K)) yH) :
        Matrix (Fin N) (Fin N) K) = S ^ a * U ^ n := by
      intro a n
      rw [rationalMatrix_specialize, hyH, hΦev]
    refine ⟨MonoidHom.mem_range.mpr ⟨_, hmap (specialize (expEval K 1 ((0 : ℕ) : K)) yH) s
      (by rw [hptH, hs, pow_one, pow_zero, mul_one])⟩, ?_⟩
    -- The unipotent part `u_H ∈ H(K)` and a positive power of it in `H⁰(K)`.
    obtain ⟨uH, huH⟩ : ∃ uH : rationalPoints H,
        ((ρ.restrict j).rationalMatrix uH : Matrix (Fin N) (Fin N) K) = U :=
      ⟨specialize (expEval K 0 ((1 : ℕ) : K)) yH, by rw [hptH, pow_zero, pow_one, one_mul]⟩
    have he : 0 < IdentityComponent.positivePowerExponent H uH :=
      IdentityComponent.positivePowerExponent_pos H uH
    let p : rationalPoints (identityComponent H) := IdentityComponent.positivePowerPoint H uH
    have hp : rationalPoints.map (identityComponentι H) p =
        uH ^ IdentityComponent.positivePowerExponent H uH :=
      IdentityComponent.positivePowerPoint_inclusion H uH
    -- Lift the polynomial family `k ↦ U ^ (e k)` into `H⁰` and specialize at `1 / e`.
    have : IsAffine (identityComponent H).X.left :=
      isAffine_of_isAffineHom (identityComponent H).X.hom
    have hζ : IsClosedSubgroup (ρ.restrict (identityComponentι H ≫ j)) :=
      isClosedSubgroup_restrict ρ hρ _ (by
        change IsClosedImmersion ((identityComponentι H).hom.hom.left ≫ j.hom.hom.left)
        infer_instance)
    obtain ⟨Ψ, hΨ, hΨk, hΨe⟩ := exists_polynomial_unipotent_family U hU _ he
    obtain ⟨y', hy'⟩ := exists_affinePoint_of_specializations
      (ρ.restrict (identityComponentι H ≫ j)) hζ K[X]
      (fun k : ℕ => (aeval (k : K) : K[X] →ₐ[K] K))
      (fun b hb => UnipotentMatrix.polynomial_eq_zero_of_eval_natCast K b fun k => by
        simpa using hb k) hΨ.unit fun k => ⟨p ^ k, by
          rw [IsUnit.unit_spec]
          change _ = (aeval (k : K)).mapMatrix Ψ
          rw [hΨk, ← MatrixRepresentation.restrict_comp, rationalMatrix_restrict,
            ← rationalPoints.map_apply, map_pow, hp, ← pow_mul, map_pow,
            Units.val_pow_eq_pow_val, huH]⟩
    refine MonoidHom.mem_range.mpr ⟨specialize (aeval ((IdentityComponent.positivePowerExponent
      H uH : K))⁻¹) y', ?_⟩
    apply hinj
    apply Units.ext
    rw [rationalPoints.map_apply, ← rationalMatrix_restrict, rationalMatrix_specialize, hy',
      IsUnit.unit_spec, hΨe, hu]

end Langlands.GroupScheme
