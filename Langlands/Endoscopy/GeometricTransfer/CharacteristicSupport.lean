import Langlands.Endoscopy.GeometricTransfer.RationalJordanSupport
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.GroupScheme.Rational.RealCompactMatrixPoints
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.BaseChange.WeylDiscriminantTopology

/-! # Continuous Jordan parameters in a twisted space with a central origin -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.GeometricTransfer

open SimultaneousTransfer Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped SimultaneousTransfer.PointInstances

universe u

namespace CentralChart
section
open Matrix _root_.Polynomial
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem det_sub {R : Type*} [CommRing R] [IsDomain R] {A N : Matrix n n R}
    (ha : A.det ≠ 0) (hc : Commute A N) (hn : IsNilpotent N) :
    (A - N).det = A.det := by
  have hr := isRegular_of_isLeftRegular_det (A := A) (fun _ _ h => mul_left_cancel₀ ha h)
  have hcomm : Commute N A.adjugate := by
    apply hr.left
    dsimp only
    rw [← mul_assoc, hc.eq, mul_assoc N, mul_adjugate, ← mul_assoc, mul_adjugate,
      Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have hp := sub_eq_zero.mp (isNilpotent_charpoly_sub_pow_of_isNilpotent
    (hcomm.isNilpotent_mul_right hn)).eq_zero
  have he := congrArg (Polynomial.eval A.det) hp
  rw [eval_charpoly, eval_pow, eval_X, scalar_apply, ← smul_one_eq_diagonal] at he
  have hdet : A.det * A.adjugate.det = A.det ^ Fintype.card n := by
    rw [← det_mul, mul_adjugate, det_smul, det_one, mul_one]
  have hne : A.adjugate.det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdet
    exact pow_ne_zero _ ha hdet.symm
  apply mul_right_cancel₀ hne
  rw [hdet, ← det_mul, sub_mul, mul_adjugate, he]

/-- A commuting nilpotent perturbation preserves the characteristic polynomial. -/
theorem charpoly_add {R : Type*} [CommRing R] [IsDomain R] {A N : Matrix n n R}
    (hc : Commute A N) (hn : IsNilpotent N) : (A + N).charpoly = A.charpoly := by
  let f : Matrix n n R →+* Matrix n n R[X] := (Polynomial.C : R →+* R[X]).mapMatrix
  have hcomm : Commute A.charmatrix (f N) :=
    (show Commute (Matrix.scalar n (X : R[X])) (f N) from
      Matrix.scalar_comm X (Commute.all _) _).sub_left (hc.map f)
  have he : (A + N).charmatrix = A.charmatrix - f N := by
    rw [charmatrix, charmatrix, map_add, ← sub_sub]
  rw [charpoly, he]
  exact det_sub A.charpoly_monic.ne_zero hcomm (hn.map f)

end
end CentralChart

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "extG" => rationalExtend F (AlgebraicClosure F) G

/-- A rational semisimple origin fixed by every geometric twisted conjugation. -/
structure CentralChart (α : G ≅ G) where
  base : rationalPoints G
  semisimple : TwistedSemisimple α base
  fixed : ∀ g, (StableRepresentatives.twistK α).conj g (extG base) = extG base

namespace CentralChart
variable {α : G ≅ G} (c : CentralChart α)

theorem fixed_rational [IsAffineHom G.X.hom] (g : rationalPoints G) :
    (rationalTwist α).conj g c.base = c.base := by
  apply StableRepresentatives.ext_injective
  rw [StableRepresentatives.conj_ext, c.fixed]

private theorem translate {A : Type*} [Group A] (σ : A ≃* A) (g x z : A)
    (h : g⁻¹ * z * σ g = z) :
    g⁻¹ * x * σ g * z⁻¹ = g⁻¹ * (x * z⁻¹) * g := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at h
  rw [h]
  group

def characteristic (x : rationalPoints G) (n : ℕ) (ρ : MatrixRepresentation G (Fin n))
    (k : ℕ) : F :=
  ((ρ.rationalMatrix (x * c.base⁻¹)).val - 1).charpoly.coeff k

theorem geometric {x y : rationalPoints G} (h : geometricConjugate α x y) :
    c.characteristic y = c.characteristic x := by
  obtain ⟨g, hg⟩ := (StableRepresentatives.geometricConjugate_iff α x y).mp h
  have he : extG (y * c.base⁻¹) = g⁻¹ * extG (x * c.base⁻¹) * g := by
    rw [map_mul, map_inv, map_mul, map_inv, ← hg]
    exact translate (rationalPoints.mapEquiv
      ((GroupScheme.baseChange (baseMap F (AlgebraicClosure F))).mapIso α))
      g (extG x) (extG c.base) (c.fixed g)
  funext n ρ k
  apply congrArg (fun p : Polynomial F => p.coeff k)
  let i := algebraMap F (AlgebraicClosure F)
  apply Polynomial.map_injective i i.injective
  let τ := (ρ.baseChange (baseMap F (AlgebraicClosure F))).rationalMatrix
  have hm (a : rationalPoints G) :
      ((ρ.rationalMatrix a).val - 1).charpoly.map i =
        ((τ (extG a)).val - 1).charpoly := by
    dsimp only [τ]
    rw [RealCompactForm.rationalMatrix_baseChange_extend, ← Matrix.charpoly_map,
      ← RingHom.mapMatrix_apply, map_sub, map_one]
    rfl
  rw [hm, hm, he, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  let B := (τ (extG (x * c.base⁻¹))).val
  have e : ((τ g)⁻¹).val * B * (τ g).val - 1 =
      (τ g).val⁻¹ * (B - 1) * (τ g).val := by
    rw [Matrix.coe_units_inv, mul_sub, sub_mul, mul_one, ← Matrix.coe_units_inv, Units.inv_mul]
  rw [e, Matrix.charpoly_units_conj']

theorem continuous [TopologicalSpace F] [IsTopologicalRing F] [IsAffine G.X.left] :
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F G.X
    Continuous c.characteristic := by
  let _ := Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F G.X
  refine continuous_pi fun n => continuous_pi fun ρ => continuous_pi fun k => ?_
  simp only [characteristic, map_mul, Units.val_mul]
  exact (Langlands.BaseChange.continuous_matrix_charpoly_coeff k).comp
    ((ρ.rationalMatrixContinuousMap.continuous.mul continuous_const).sub continuous_const)

theorem jordan [CharZero F] [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) :
    JordanParameter α c.characteristic := by
  constructor
  · intro x
    rw [overSemisimple_eq_preimage hG]
    exact mem_univ _
  intro s _ v hv hu
  have hc : Commute v (s * c.base⁻¹) := by
    have e := translate (rationalPoints.mapEquiv α) v s c.base (c.fixed_rational v)
    change v⁻¹ * s * rationalPoints.mapEquiv α v = s at hv
    rw [hv, mul_assoc v⁻¹, eq_inv_mul_iff_mul_eq] at e
    exact e
  funext n ρ k
  let τ := (Units.coeHom _).comp ρ.rationalMatrix
  let V := τ v
  let A := τ (s * c.base⁻¹)
  have h : Commute (V - 1) A := (hc.map τ).sub_left (Commute.one_left _)
  have h' : Commute (A - 1) ((V - 1) * A) :=
    (h.symm.mul_right (Commute.refl A)).sub_left (Commute.one_left _)
  change (τ (v * s * c.base⁻¹) - 1).charpoly.coeff k = (A - 1).charpoly.coeff k
  rw [mul_assoc, map_mul]
  have e : V * A - 1 = A - 1 + (V - 1) * A := by
    rw [sub_mul, one_mul]
    abel
  rw [e, charpoly_add h' (h.isNilpotent_mul_right (hu n ρ))]

theorem fiber [IsAffineHom G.X.hom] :
    c.characteristic ⁻¹' {c.characteristic c.base} = overSemisimple α {c.base} := by
  ext x
  constructor
  · intro hx
    change c.characteristic x = c.characteristic c.base at hx
    refine ⟨c.base, rfl, c.semisimple, x * c.base⁻¹, c.fixed_rational _, ?_, inv_mul_cancel_right _ _⟩
    intro n ρ
    have hp : ((ρ.rationalMatrix (x * c.base⁻¹)).val - 1).charpoly = Polynomial.X ^ n := by
      ext k
      have he := congrFun (congrFun (congrFun hx n) ρ) k
      rw [characteristic, characteristic, mul_inv_cancel, map_one, Units.val_one,
        sub_self, Matrix.charpoly_zero, Fintype.card_fin] at he
      exact he
    refine ⟨n, ?_⟩
    have h := Matrix.aeval_self_charpoly ((ρ.rationalMatrix (x * c.base⁻¹)).val - 1)
    rwa [hp, map_pow, Polynomial.aeval_X] at h
  · rintro ⟨s, hs, _, u, _, hu, rfl⟩
    obtain rfl : s = c.base := hs
    change c.characteristic (u * c.base) = c.characteristic c.base
    funext n ρ k
    have hp := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
      (hu n ρ)).eq_zero
    rw [characteristic, characteristic, mul_inv_cancel_right, mul_inv_cancel, map_one,
      Units.val_one, sub_self, Matrix.charpoly_zero, hp]

variable {n : ℕ} (ρ : MatrixRepresentation G (Fin n))

/-- Coefficients below the leading term in a single representation. -/
def coordinates (x : rationalPoints G) : Fin n → F :=
  fun i => c.characteristic x n ρ i

theorem coordinates_geometric {x y : rationalPoints G} (h : geometricConjugate α x y) :
    c.coordinates ρ y = c.coordinates ρ x := by
  unfold coordinates
  rw [c.geometric h]

theorem coordinates_continuous [TopologicalSpace F] [IsTopologicalRing F] [IsAffine G.X.left] :
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F G.X
    Continuous (c.coordinates ρ) := by
  let _ := Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F G.X
  have h := continuous_pi_iff.mp c.continuous n
  have hρ := continuous_pi_iff.mp h ρ
  exact continuous_pi fun i => continuous_pi_iff.mp hρ (i : ℕ)

theorem coordinates_jordan [CharZero F] [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) :
    JordanParameter α (c.coordinates ρ) := by
  apply (jordanParameter_iff hG _ _).mpr
  intro x
  unfold coordinates
  rw [(jordanParameter_iff hG _ _).mp (c.jordan hG) x]

theorem coordinates_base : c.coordinates ρ c.base = 0 := by
  ext i
  rw [coordinates, characteristic, mul_inv_cancel, map_one, Units.val_one,
    sub_self, Matrix.charpoly_zero, Fintype.card_fin, Polynomial.coeff_X_pow]
  simp [i.isLt.ne]

theorem coordinates_fiber [CharZero F] [IsAffineHom G.X.hom] (hρ : IsClosedSubgroup ρ) :
    c.coordinates ρ ⁻¹' {0} = overSemisimple α {c.base} := by
  ext x
  constructor
  · intro hx
    change c.coordinates ρ x = 0 at hx
    refine ⟨c.base, rfl, c.semisimple, x * c.base⁻¹, c.fixed_rational _, ?_,
      inv_mul_cancel_right _ _⟩
    apply TraceFormula.GeometricKernel.isUnipotentSection_of_isClosedSubgroup ρ hρ
    let A := (ρ.rationalMatrix (x * c.base⁻¹)).val - 1
    have hd : A.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hp : A.charpoly = Polynomial.X ^ n := by
      ext k
      rw [Polynomial.coeff_X_pow]
      rcases lt_trichotomy k n with h | rfl | h
      · simpa [h.ne, h.ne'] using
          (show A.charpoly.coeff k = 0 from congrFun hx ⟨k, h⟩)
      · simpa [hd] using A.charpoly_monic.coeff_natDegree
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt h), h.ne']
    refine ⟨n, ?_⟩
    have e := Matrix.aeval_self_charpoly A
    rwa [hp, map_pow, Polynomial.aeval_X] at e
  · rw [← c.fiber]
    intro hx
    change c.characteristic x = c.characteristic c.base at hx
    change c.coordinates ρ x = 0
    rw [← c.coordinates_base ρ]
    unfold coordinates
    rw [hx]

end CentralChart
end Langlands.Endoscopy.GeometricTransfer
