import Langlands.GroupScheme.Unipotent.ExponentialCoordinates
import Langlands.GroupScheme.Lie.ConjugationSemisimple
import Langlands.Endoscopy.Weighted.LocalExponential.CoordinateGraph
import Langlands.Endoscopy.Weighted.LocalExponential.LocalRadius

/-! # Exponential coordinates on a unipotent group: the series graph and a fixed basis -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Unipotent

open UnitriangularEquations

open private Langlands.Endoscopy.Weighted.LocalExp.leibniz_iterate from
  Langlands.Endoscopy.Weighted.LocalExponential.CoordinateSeries
open private Langlands.Endoscopy.Weighted.LocalExp.divided_power_entry from
  Langlands.Endoscopy.Weighted.LocalExponential.CoordinateGraph

variable {F : Type u} [Field F] {U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom U.X.hom]

local instance : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom

section PolynomialLaw

open MvPolynomial

/-- A linear map from coordinate vectors to matrices, applied to a vector of polynomials. -/
private def polyMatrix {m r : ℕ} {σ : Type*} (A : (Fin m → F) →ₗ[F] Matrix (Fin r) (Fin r) F)
    (v : Fin m → MvPolynomial σ F) : Matrix (Fin r) (Fin r) (MvPolynomial σ F) :=
  ∑ k, v k • (A (Pi.single k 1)).map (algebraMap F (MvPolynomial σ F))

private theorem map_polyMatrix {m r : ℕ} {σ : Type*}
    (A : (Fin m → F) →ₗ[F] Matrix (Fin r) (Fin r) F) (v : Fin m → MvPolynomial σ F)
    (z : σ → F) :
    (polyMatrix A v).map (eval z) = A fun k => eval z (v k) := by
  have hx : (fun k => eval z (v k)) = ∑ k, eval z (v k) • (Pi.single k 1 : Fin m → F) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  ext i j
  simp [polyMatrix, Matrix.sum_apply, map_sum]

/-- The truncated logarithm of a product of truncated exponentials of linear images of two
vectors, read through a linear map, is given by polynomials in the coordinates of the two
vectors. -/
theorem exists_polynomial_ulog_uexp_mul {m r : ℕ}
    (A : (Fin m → F) →ₗ[F] Matrix (Fin r) (Fin r) F)
    (L : Matrix (Fin r) (Fin r) F →ₗ[F] (Fin m → F)) (N : ℕ) :
    ∃ p : Fin m → MvPolynomial (Fin m ⊕ Fin m) F, ∀ x y i,
      L (ulog F N (uexp F N (A x) * uexp F N (A y))) i = eval (Sum.elim x y) (p i) := by
  let Q : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m ⊕ Fin m) F) :=
    ulog F N (uexp F N (polyMatrix A fun k => X (Sum.inl k)) *
      uexp F N (polyMatrix A fun k => X (Sum.inr k)))
  refine ⟨fun i => ∑ a, ∑ b, C (L (Matrix.single a b 1) i) * Q a b, fun x y i => ?_⟩
  have hQ : Q.map (eval (Sum.elim x y)) = ulog F N (uexp F N (A x) * uexp F N (A y)) := by
    have h := map_ulog ((aeval (Sum.elim x y)).mapMatrix :
        Matrix (Fin r) (Fin r) (MvPolynomial (Fin m ⊕ Fin m) F) →ₐ[F] Matrix (Fin r) (Fin r) F) N
      (uexp F N (polyMatrix A fun k => X (Sum.inl k)) *
        uexp F N (polyMatrix A fun k => X (Sum.inr k)))
    rw [map_mul, map_uexp, map_uexp] at h
    simp only [AlgHom.mapMatrix_apply] at h
    change Q.map (eval (Sum.elim x y)) =
      ulog F N (uexp F N ((polyMatrix A fun k => X (Sum.inl k)).map (eval (Sum.elim x y))) *
        uexp F N ((polyMatrix A fun k => X (Sum.inr k)).map (eval (Sum.elim x y)))) at h
    rw [map_polyMatrix, map_polyMatrix] at h
    simpa only [eval_X, Sum.elim_inl, Sum.elim_inr] using h
  rw [← hQ]
  conv_lhs => rw [Matrix.matrix_eq_sum_single (Q.map (eval (Sum.elim x y)))]
  simp only [map_sum, Finset.sum_apply, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show Matrix.single a b (Q.map (eval (Sum.elim x y)) a b) =
      (Q.map (eval (Sum.elim x y)) a b) • Matrix.single a b (1 : F) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.map_apply, mul_comm]

end PolynomialLaw

namespace UnitriangularCoefficients

variable {n : ℕ} (K : UnitriangularCoefficients F (AffineCoordinates.hopfAlgebra U) n)

open Langlands.GroupScheme.Lie in
/-- The universal matrix coefficients of the unitriangular representation generate the
coordinate algebra used for Lie kernels. -/
theorem adjoin_representationCoefficients :
    Algebra.adjoin (CommRingCat.of F)
      (Set.range fun p : Fin n × Fin n => representationCoefficients U K.rep p.1 p.2) = ⊤ := by
  set c := representationCoefficients U K.rep with hc_def
  let C := coordinateAlgebra U
  let ψ := affinePointHom U C (universalPoint U)
  have hψ : c = K.coordMatrix.map ψ := K.affineMatrix_rep C (universalPoint U)
  let y := AffineCoordinates.algPoint U (𝟙 (AffineCoordinates.algebra U))
  let f := pointCoordinates U (A := AffineCoordinates.algebra U) y
  have hf : K.coordMatrix = c.map f := by
    have h1 := K.affineMatrix_rep (AffineCoordinates.algebra U) y
    rw [affinePointHom_algPoint] at h1
    have h2 := affineMatrix_eq_coefficients U K.rep (A := AffineCoordinates.algebra U) y
    rw [← h2]
    exact h1.symm.trans (by rfl)
  let x : AffinePoints U C := (pointCoordinates U).symm (ψ.comp f)
  have hx : K.rep.affineMatrix C x = K.rep.affineMatrix C (universalPoint U) := by
    apply Units.ext
    refine (affineMatrix_eq_coefficients U K.rep (A := C) x).trans ?_
    rw [show pointCoordinates U x = ψ.comp f from (pointCoordinates U).apply_symm_apply _]
    change c.map (ψ.comp f) = c
    rw [show c.map (ψ.comp f) = (c.map f).map ψ by rw [Matrix.map_map]; rfl, ← hf, ← hψ]
  have hid : ψ.comp f = AlgHom.id _ _ := by
    have := congrArg (pointCoordinates U) (K.affineMatrix_rep_injective C hx)
    exact ((pointCoordinates U).apply_symm_apply (ψ.comp f)).symm.trans
      (this.trans (pointCoordinates_universalPoint U))
  rw [eq_top_iff]
  intro z _
  have hz : z = ψ (f z) := (congrArg (fun φ => φ z) hid).symm
  rw [hz]
  have hmem : f z ∈ Algebra.adjoin (CommRingCat.of F)
      (Set.range fun p : Fin n × Fin n => K.coordMatrix p.1 p.2) := by
    have h := K.adjoin_eq_top
    have h' : (f z : AffineCoordinates.hopfAlgebra U) ∈
        Algebra.adjoin F (Set.range fun p : Fin n × Fin n => K.M p.1 p.2) := by
      rw [h]; trivial
    exact h'
  have : ψ (f z) ∈ (Algebra.adjoin (CommRingCat.of F)
      (Set.range fun p : Fin n × Fin n => K.coordMatrix p.1 p.2)).map ψ :=
    Subalgebra.mem_map.2 ⟨_, hmem, rfl⟩
  rw [AlgHom.map_adjoin] at this
  convert this using 2
  rw [← Set.range_comp, hψ]
  rfl

open Langlands.GroupScheme.Lie MatrixRepresentation in
/-- The `n`-th power of the translation derivation of a tangent vector kills the universal
coefficients of the unitriangular representation, since tangent matrices are strictly upper
triangular. -/
theorem translationDerivation_pow_coefficients (X : Additive (lieKernel U F)) (i j : Fin n) :
    ((translationDerivation U X.toMul).toLinearMap ^ n)
      (representationCoefficients U K.rep i j) = 0 := by
  have hn : K.rep.tangentMatrix F X.toMul ^ n = 0 := by
    have := pow_eq_zero_of_mem_nfilt (lie_mem_nfilt (K.lieEquiv X).2)
    rwa [coe_lieEquiv, kernelDifferential_apply] at this
  have h := congrArg (fun M => M i j)
    (coordinateMatrix_translationDerivation_pow K.rep X.toMul n)
  rw [hn] at h
  simp at h
  exact h

include K in
open Langlands.GroupScheme.Lie in
/-- The translation derivation of a tangent vector is locally nilpotent on the coordinate
algebra. -/
theorem translationDerivation_locallyNilpotent (X : Additive (lieKernel U F))
    (c : coordinateAlgebra U) :
    ∃ N, ∀ m, N ≤ m → ((translationDerivation U X.toMul).toLinearMap ^ m) c = 0 := by
  have hc : c ∈ Algebra.adjoin (CommRingCat.of F)
      (Set.range fun p : Fin n × Fin n => representationCoefficients U K.rep p.1 p.2) := by
    rw [K.adjoin_representationCoefficients]; trivial
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    refine ⟨n, fun m hm => ?_⟩
    rw [← Nat.sub_add_cancel hm, pow_add, Module.End.mul_apply,
      K.translationDerivation_pow_coefficients, map_zero]
  | algebraMap r =>
    refine ⟨1, fun m hm => ?_⟩
    rw [← Nat.sub_add_cancel hm, pow_add, Module.End.mul_apply, pow_one]
    simp
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, fun m hm => by
      rw [map_add, ha m (le_of_max_le_left hm), hb m (le_of_max_le_right hm), add_zero]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, fun m hm => ?_⟩
    rw [Langlands.Endoscopy.Weighted.LocalExp.leibniz_iterate (translationDerivation U X.toMul) x y m]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases le_or_gt a ij.1 with h | h
    · rw [ha _ h, zero_mul, smul_zero]
    · rw [hb _ (by omega), mul_zero, smul_zero]

include K in
open Langlands.GroupScheme.Lie MatrixRepresentation in
/-- In every representation the exponential series of a tangent vector has only finitely many
nonzero terms. -/
theorem exists_dividedPower_eq_zero (X : Additive (lieKernel U F)) {r : ℕ}
    (ρ : MatrixRepresentation U (Fin r)) :
    ∃ N, ∀ m, N ≤ m → (m.factorial : F)⁻¹ • ρ.kernelDifferential F X ^ m = 0 := by
  choose N hN using fun p : Fin r × Fin r =>
    K.translationDerivation_locallyNilpotent X (ρ.coordinateMatrix p.1 p.2)
  refine ⟨Finset.univ.sup N, fun m hm => ?_⟩
  ext i j
  rw [← Langlands.Endoscopy.Weighted.LocalExp.divided_power_entry X ρ i j m,
    hN (i, j) m ((Finset.le_sup (Finset.mem_univ _)).trans hm), map_zero, mul_zero]
  rfl

section Exponential

variable [UniformSpace F] [IsUniformAddGroup F] [NonarchimedeanRing F] [T2Space F]
  [CharZero F]

open Langlands.Endoscopy.Weighted in
/-- The exponential coordinate of a tangent vector is its exponential in every representation. -/
theorem isLieExponential_expPoint (X : Additive (lieKernel U F)) :
    IsLieExponential U X (K.expPoint (K.lieEquiv X)) := by
  have hs : ∀ r (ρ : MatrixRepresentation U (Fin r)),
      Summable fun m : ℕ => (m.factorial : F)⁻¹ • ρ.kernelDifferential F X ^ m := by
    intro r ρ
    obtain ⟨N, hN⟩ := K.exists_dividedPower_eq_zero X ρ
    exact summable_of_ne_finset_zero (s := Finset.range N) fun m hm =>
      hN m (by simpa using hm)
  obtain ⟨g, hg, -⟩ := LocalExp.exists_rational_exp X hs
  have hY : (K.lieEquiv X : Matrix (Fin n) (Fin n) F) ^ n = 0 :=
    pow_eq_zero_of_mem_nfilt (lie_mem_nfilt (K.lieEquiv X).2)
  have hK : HasSum (fun m : ℕ => (m.factorial : F)⁻¹ • K.rep.kernelDifferential F X ^ m)
      (uexp F n (K.lieEquiv X : Matrix (Fin n) (Fin n) F)) := by
    rw [coe_lieEquiv] at hY ⊢
    exact hasSum_sum_of_ne_finset_zero fun m hm => by
      rw [pow_eq_zero_of_le (by simpa using hm) hY, smul_zero]
  have hgK := (hg n K.rep).unique hK
  rw [← K.rationalMatrix_expPoint] at hgK
  rwa [K.rationalMatrix_rep_injective hgK] at hg

end Exponential

section Coordinates

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [CharZero F] {m : ℕ}

open Langlands.AlgebraicGeometry.PointTopology in
/-- Exponential coordinates on the rational points in a given linear coordinate system of the
Lie algebra. The group law is polynomial, and for every automorphism of `U` it is triangular
along a stable flag of length the matrix size `n`. -/
theorem exists_expCoord (c : Additive (lieKernel U F) ≃ₗ[F] (Fin m → F)) :
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    ∃ E : (Fin m → F) ≃ₜ rationalPoints U,
      (∀ x, E x = K.expPoint (K.lieEquiv (c.symm x))) ∧
      (∀ x, E (-x) = (E x)⁻¹) ∧
      (∃ p : Fin m → MvPolynomial (Fin m ⊕ Fin m) F, ∀ x y i,
        E.symm (E x * E y) i = MvPolynomial.eval (Sum.elim x y) (p i)) ∧
      (∀ (a : U ⟶ U) x, rationalPoints.map a (E x) =
        E (c (Lie.targetMapLinear a F (c.symm x)))) ∧
      ∀ α : U ≅ U, ∃ W : ℕ → Submodule F (Fin m → F),
        W 0 = ⊤ ∧ W n = ⊥ ∧ Antitone W ∧
        (∀ k, (W k).map (c.toLinearMap ∘ₗ Lie.targetMapLinear α.hom F ∘ₗ c.symm.toLinearMap) =
          W k) ∧
        ∀ k a b s t, s ∈ W k → t ∈ W k →
          E.symm (E (a + s) * E (b + t)) - E.symm (E a * E b) - (s + t) ∈ W (k + 1) := by
  let : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
  let b : K.equations.lie ≃ₗ[F] (Fin m → F) := K.lieEquiv.symm.trans c
  let sub := K.equations.lie.subtype
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective sub (Submodule.ker_subtype _)
  have hΦ := K.isEmbedding_rationalMatrix
  let E : (Fin m → F) ≃ₜ rationalPoints U :=
    { b.symm.toEquiv.trans K.expEquiv with
      continuous_toFun := by
        show Continuous fun x => K.expPoint (b.symm x)
        refine hΦ.continuous_iff.2 ?_
        have h : ((fun g : rationalPoints U =>
            (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F)) ∘
              fun x => K.expPoint (b.symm x)) =
            fun x => uexp F n ((sub ∘ₗ b.symm.toLinearMap) x) :=
          funext fun x => K.rationalMatrix_expPoint _
        rw [h]
        exact continuous_uexp.comp (LinearMap.continuous_on_pi _)
      continuous_invFun := by
        show Continuous fun g => b (K.logPoint g)
        have h : (fun g => b (K.logPoint g)) = fun g => (b.toLinearMap ∘ₗ r)
            (ulog F n (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F)) := by
          funext g
          rw [← coe_logPoint]
          show b (K.logPoint g) = b (r (sub (K.logPoint g)))
          rw [← LinearMap.comp_apply r sub, hr, LinearMap.id_apply]
        rw [h]
        exact (continuous_linearMap_matrix _).comp (continuous_ulog.comp hΦ.continuous) }
  have hE : ∀ x, E x = K.expPoint (b.symm x) := fun _ => rfl
  have hEs : ∀ g, E.symm g = b (K.logPoint g) := fun _ => rfl
  have hb : ∀ x, b.symm x = K.lieEquiv (c.symm x) := fun _ => rfl
  refine ⟨E, fun x => hE x, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hE, hE, map_neg, expPoint_neg]
  · obtain ⟨p, hp⟩ := exists_polynomial_ulog_uexp_mul (sub ∘ₗ b.symm.toLinearMap)
      (b.toLinearMap ∘ₗ r) n
    refine ⟨p, fun x y i => ?_⟩
    rw [← hp, hEs, hE, hE, logPoint_mul]
    refine congrArg (fun v : Fin m → F => v i) ?_
    show b (K.equations.logMul (b.symm x) (b.symm y)) =
      b (r (sub (K.equations.logMul (b.symm x) (b.symm y))))
    rw [← LinearMap.comp_apply r sub, hr, LinearMap.id_apply]
  · intro a x
    rw [hE, hE, map_expPoint]
    congr 1
    rw [hb, hb, LinearEquiv.symm_apply_apply, lieEquiv_targetMapLinear]
  · intro α
    let φ := K.endo α.hom
    have hinj : Function.Injective φ.diffLie :=
      φ.diffLie_injective_of_inverse (K.endo α.inv) fun g hg => K.polyMap_endo_inv α hg
    refine ⟨fun k => (φ.flag k).map b.toLinearMap, ?_, ?_, ?_, ?_, ?_⟩
    · show (φ.flag 0).map b.toLinearMap = ⊤
      rw [φ.flag_zero, Submodule.map_top, LinearEquiv.range]
    · show (φ.flag n).map b.toLinearMap = ⊥
      rw [φ.flag_eq_bot, Submodule.map_bot]
    · exact fun i j h => Submodule.map_mono (φ.flag_antitone h)
    · intro k
      have hT : c.toLinearMap ∘ₗ Lie.targetMapLinear α.hom F ∘ₗ c.symm.toLinearMap =
          (b.toLinearMap ∘ₗ φ.diffLie) ∘ₗ b.symm.toLinearMap := by
        refine LinearMap.ext fun x => ?_
        show c (Lie.targetMapLinear α.hom F (c.symm x)) =
          c (K.lieEquiv.symm (φ.diffLie (b.symm x)))
        rw [hb, ← lieEquiv_targetMapLinear, LinearEquiv.symm_apply_apply]
      have hc : ((b.toLinearMap ∘ₗ φ.diffLie) ∘ₗ b.symm.toLinearMap) ∘ₗ b.toLinearMap =
          b.toLinearMap ∘ₗ φ.diffLie := by
        refine LinearMap.ext fun w => ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      show ((φ.flag k).map b.toLinearMap).map _ = (φ.flag k).map b.toLinearMap
      rw [hT, ← Submodule.map_comp, hc, Submodule.map_comp, φ.map_diffLie_flag hinj]
    · intro k x y s t hs ht
      obtain ⟨s', hs', rfl⟩ := hs
      obtain ⟨t', ht', rfl⟩ := ht
      simp only [hE, hEs, logPoint_mul, map_add, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      rw [← map_add b s' t', ← map_sub, ← map_sub]
      exact Submodule.mem_map_of_mem (φ.logMul_perturb_mem_flag _ _ hs' ht')

end Coordinates

end UnitriangularCoefficients

end Langlands.GroupScheme.Unipotent
