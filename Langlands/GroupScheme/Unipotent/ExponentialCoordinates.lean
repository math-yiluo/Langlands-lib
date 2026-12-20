import Langlands.GroupScheme.Unipotent.SchemeUnitriangular
import Langlands.GroupScheme.Rational.MatrixEmbeddingDetOne
import Langlands.GroupScheme.AffineCoordinatesFiniteType

/-!
# Exponential coordinates on a unipotent group in characteristic zero

Let `U` be a unipotent affine group scheme of finite type over a topological field `F` of
characteristic zero. A unitriangular matrix of Hopf coefficients of `U` gives a closed
representation `ρ : U ⟶ GL_n` with unitriangular matrices. The truncated exponential and
logarithm of nilpotent matrices identify the tangent space at `1` of the matrix equations of
`U`, hence the Lie algebra of `U`, with the rational points of `U`, as a homeomorphism for the
topology of rational points. In these coordinates:

* every endomorphism of `U` acts on rational points by its differential;
* for an automorphism `α`, the group law is triangular with identity diagonal along a flag of
  `dα`-stable subspaces.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.Unipotent

open UnitriangularEquations

section Continuity

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}

/-- The truncated exponential is a polynomial map of matrices, hence continuous. -/
theorem continuous_uexp :
    Continuous (uexp F n : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  show Continuous fun a : Matrix (Fin n) (Fin n) F =>
    ∑ i ∈ Finset.range n, (((Nat.factorial i : ℕ) : F)⁻¹) • a ^ i
  exact continuous_finsetSum _ fun i _ => by fun_prop

/-- The truncated logarithm is a polynomial map of matrices, hence continuous. -/
theorem continuous_ulog :
    Continuous (ulog F n : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  show Continuous fun g : Matrix (Fin n) (Fin n) F =>
    ∑ i ∈ Finset.range n, ((-1 : F) ^ (i + 1) / i) • (g - 1) ^ i
  exact continuous_finsetSum _ fun i _ => by fun_prop

omit [IsTopologicalRing F] in
/-- Linear maps out of the space of matrices with the entrywise topology are continuous. -/
theorem continuous_linearMap_matrix {M : Type*} [AddCommMonoid M] [Module F M]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul F M]
    (f : Matrix (Fin n) (Fin n) F →ₗ[F] M) : Continuous f := by
  let c : (Fin n × Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F :=
    LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.proj (i, j)
  have hc : Continuous fun Y : Matrix (Fin n) (Fin n) F => fun p : Fin n × Fin n => Y p.1 p.2 :=
    continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
  exact (LinearMap.continuous_on_pi (f ∘ₗ c)).comp hc

end Continuity

variable {F : Type u} [Field F] {U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom U.X.hom]

local instance : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom

namespace UnitriangularCoefficients

variable {n : ℕ} (K : UnitriangularCoefficients F (AffineCoordinates.hopfAlgebra U) n)

theorem lieEquiv_targetMapLinear (a : U ⟶ U) (X : Additive (lieKernel U F)) :
    K.lieEquiv (Lie.targetMapLinear a F X) = (K.endo a).diffLie (K.lieEquiv X) := by
  apply Subtype.ext
  rw [coe_lieEquiv, UnitriangularEquations.PolyEndo.coe_diffLie, coe_lieEquiv,
    kernelDifferential_rep_targetMapLinear]

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- The polynomial endomorphism of an automorphism's inverse inverts it on rational
solutions. -/
theorem polyMap_endo_inv (α : U ≅ U) {g : Matrix (Fin n) (Fin n) F}
    (hg : g ∈ K.equations.points F) :
    polyMap (K.endo α.inv).P (polyMap (K.endo α.hom).P g) = g := by
  obtain ⟨h, rfl⟩ := K.exists_rationalMatrix_rep_eq hg
  rw [← rationalMatrix_rep_map, ← rationalMatrix_rep_map, rationalPoints.map_apply,
    rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id,
    Grp.id_hom_hom, Category.comp_id]

/-- The matrices of the unitriangular representation embed the rational points. -/
theorem isEmbedding_rationalMatrix [T2Space F] :
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    IsEmbedding fun g : rationalPoints U => (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F) := by
  refine K.rep.isEmbedding_rationalMatrix_val K.isClosedSubgroup_rep fun g => ?_
  have h := sub_one_mem_nfilt (K.rationalMatrix_rep_mem_points g)
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    have := h i i (by omega)
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at this
  · intro i j hij
    simp only [id] at hij
    have := h i j (by have := Fin.lt_def.1 hij; omega)
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hij.ne', sub_zero] at this

variable [CharZero F]

/-- The rational point whose matrix is the exponential of a tangent vector. -/
def expPoint (w : K.equations.lie) : rationalPoints U :=
  (K.exists_rationalMatrix_rep_eq (uexp_mem_points w.2)).choose

theorem rationalMatrix_expPoint (w : K.equations.lie) :
    (K.rep.rationalMatrix (K.expPoint w) : Matrix (Fin n) (Fin n) F) =
      uexp F n (w : Matrix (Fin n) (Fin n) F) :=
  (K.exists_rationalMatrix_rep_eq (uexp_mem_points w.2)).choose_spec

/-- The logarithm of the matrix of a rational point, as a tangent vector. -/
def logPoint (g : rationalPoints U) : K.equations.lie :=
  ⟨ulog F n (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F),
    ulog_mem_lie (K.rationalMatrix_rep_mem_points g)⟩

theorem coe_logPoint (g : rationalPoints U) :
    (K.logPoint g : Matrix (Fin n) (Fin n) F) =
      ulog F n (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F) :=
  rfl

theorem logPoint_expPoint (w : K.equations.lie) : K.logPoint (K.expPoint w) = w := by
  apply Subtype.ext
  rw [coe_logPoint, rationalMatrix_expPoint,
    ulog_uexp (pow_eq_zero_of_mem_nfilt (lie_mem_nfilt w.2))]

theorem expPoint_logPoint (g : rationalPoints U) : K.expPoint (K.logPoint g) = g := by
  apply K.rationalMatrix_rep_injective
  show (K.rep.rationalMatrix _ : Matrix (Fin n) (Fin n) F) = K.rep.rationalMatrix g
  rw [rationalMatrix_expPoint, coe_logPoint, uexp_ulog
    (pow_eq_zero_of_mem_nfilt (sub_one_mem_nfilt (K.rationalMatrix_rep_mem_points g)))]

/-- Exponential and logarithm identify the tangent vectors with the rational points. -/
def expEquiv : K.equations.lie ≃ rationalPoints U where
  toFun := K.expPoint
  invFun := K.logPoint
  left_inv := K.logPoint_expPoint
  right_inv := K.expPoint_logPoint

theorem expPoint_zero : K.expPoint 0 = 1 := by
  apply K.rationalMatrix_rep_injective
  show (K.rep.rationalMatrix _ : Matrix (Fin n) (Fin n) F) = K.rep.rationalMatrix 1
  rw [rationalMatrix_expPoint, map_one, Units.val_one, Submodule.coe_zero]
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m => exact uexp_zero_right m

theorem expPoint_neg (w : K.equations.lie) : K.expPoint (-w) = (K.expPoint w)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (K.rationalMatrix_rep_injective ?_)
  show (K.rep.rationalMatrix _ : Matrix (Fin n) (Fin n) F) = K.rep.rationalMatrix 1
  rw [map_mul, Units.val_mul, rationalMatrix_expPoint, rationalMatrix_expPoint, map_one,
    Units.val_one, Submodule.coe_neg]
  exact uexp_neg_mul_uexp (pow_eq_zero_of_mem_nfilt (lie_mem_nfilt w.2))

/-- In exponential coordinates, the product is the logarithm of the product of
exponentials. -/
theorem logPoint_mul (w w' : K.equations.lie) :
    K.logPoint (K.expPoint w * K.expPoint w') = K.equations.logMul w w' := by
  apply Subtype.ext
  rw [coe_logPoint, map_mul, Units.val_mul, rationalMatrix_expPoint, rationalMatrix_expPoint,
    UnitriangularEquations.coe_logMul]

/-- An endomorphism of `U` acts on exponentials through its differential. -/
theorem map_expPoint (a : U ⟶ U) (w : K.equations.lie) :
    rationalPoints.map a (K.expPoint w) = K.expPoint ((K.endo a).diffLie w) := by
  apply K.rationalMatrix_rep_injective
  show (K.rep.rationalMatrix _ : Matrix (Fin n) (Fin n) F) = K.rep.rationalMatrix _
  rw [rationalMatrix_rep_map, rationalMatrix_expPoint, rationalMatrix_expPoint,
    UnitriangularEquations.PolyEndo.coe_diffLie, (K.endo a).polyMap_uexp w.2]

include K in
/-- Exponential coordinates on the rational points attached to unitriangular Hopf
coefficients. -/
theorem exists_expCoordinates [T2Space F] :
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    ∃ (d : ℕ) (e : Additive (lieKernel U F) ≃ₗ[F] (Fin d → F))
      (E : (Fin d → F) ≃ₜ rationalPoints U),
      E 0 = 1 ∧ (∀ x, E (-x) = (E x)⁻¹) ∧
      (∀ (a : U ⟶ U) x, rationalPoints.map a (E x) =
        E (e (Lie.targetMapLinear a F (e.symm x)))) ∧
      ∀ α : U ≅ U, ∃ (N : ℕ) (W : ℕ → Submodule F (Fin d → F)),
        W 0 = ⊤ ∧ W N = ⊥ ∧ Antitone W ∧
        (∀ k, (W k).map (e.toLinearMap ∘ₗ Lie.targetMapLinear α.hom F ∘ₗ e.symm.toLinearMap) =
          W k) ∧
        ∀ k a b s t, s ∈ W k → t ∈ W k →
          E.symm (E (a + s) * E (b + t)) - E.symm (E a * E b) - (s + t) ∈ W (k + 1) := by
  let : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
  let b := (Module.finBasis F K.equations.lie).equivFun
  let sub := K.equations.lie.subtype
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective sub (Submodule.ker_subtype _)
  have hΦ := K.isEmbedding_rationalMatrix
  let E : (Fin (Module.finrank F K.equations.lie) → F) ≃ₜ rationalPoints U :=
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
  refine ⟨_, K.lieEquiv.trans b, E, ?_, ?_, ?_, ?_⟩
  · rw [hE, map_zero, expPoint_zero]
  · intro x
    rw [hE, hE, map_neg, expPoint_neg]
  · intro a x
    rw [hE, hE, map_expPoint]
    congr 1
    show (K.endo a).diffLie (b.symm x) =
      b.symm (b (K.lieEquiv (Lie.targetMapLinear a F (K.lieEquiv.symm (b.symm x)))))
    rw [LinearEquiv.symm_apply_apply, lieEquiv_targetMapLinear, LinearEquiv.apply_symm_apply]
  · intro α
    let φ := K.endo α.hom
    have hinj : Function.Injective φ.diffLie :=
      φ.diffLie_injective_of_inverse (K.endo α.inv) fun g hg => K.polyMap_endo_inv α hg
    refine ⟨n, fun k => (φ.flag k).map b.toLinearMap, ?_, ?_, ?_, ?_, ?_⟩
    · show (φ.flag 0).map b.toLinearMap = ⊤
      rw [φ.flag_zero, Submodule.map_top, LinearEquiv.range]
    · show (φ.flag n).map b.toLinearMap = ⊥
      rw [φ.flag_eq_bot, Submodule.map_bot]
    · exact fun i j h => Submodule.map_mono (φ.flag_antitone h)
    · intro k
      have hT : (K.lieEquiv.trans b).toLinearMap ∘ₗ Lie.targetMapLinear α.hom F ∘ₗ
          (K.lieEquiv.trans b).symm.toLinearMap =
          (b.toLinearMap ∘ₗ φ.diffLie) ∘ₗ b.symm.toLinearMap := by
        refine LinearMap.ext fun x => ?_
        show b (K.lieEquiv (Lie.targetMapLinear α.hom F (K.lieEquiv.symm (b.symm x)))) =
          b (φ.diffLie (b.symm x))
        rw [lieEquiv_targetMapLinear, LinearEquiv.apply_symm_apply]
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

end UnitriangularCoefficients

/-- Exponential coordinates on the rational points of a unipotent group of finite type over a
topological field of characteristic zero. -/
theorem exists_expCoordinates [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyOfFiniteType U.X.hom] (hU : IsUnipotent U) :
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    ∃ (d : ℕ) (e : Additive (lieKernel U F) ≃ₗ[F] (Fin d → F))
      (E : (Fin d → F) ≃ₜ rationalPoints U),
      E 0 = 1 ∧ (∀ x, E (-x) = (E x)⁻¹) ∧
      (∀ (a : U ⟶ U) x, rationalPoints.map a (E x) =
        E (e (Lie.targetMapLinear a F (e.symm x)))) ∧
      ∀ α : U ≅ U, ∃ (N : ℕ) (W : ℕ → Submodule F (Fin d → F)),
        W 0 = ⊤ ∧ W N = ⊥ ∧ Antitone W ∧
        (∀ k, (W k).map (e.toLinearMap ∘ₗ Lie.targetMapLinear α.hom F ∘ₗ e.symm.toLinearMap) =
          W k) ∧
        ∀ k a b s t, s ∈ W k → t ∈ W k →
          E.symm (E (a + s) * E (b + t)) - E.symm (E a * E b) - (s + t) ∈ W (k + 1) := by
  let A := AffineCoordinates.hopfAlgebra U
  have : Algebra.FiniteType F A := AffineCoordinates.algebraFiniteType U
  obtain ⟨n, M, hcomul, hcounit, hgen, hdiag, hlow⟩ :=
    Algebra.GradedHopf.exists_unitriangular_matrixCoefficients A
      (IsUnipotent.of_iso (AffineCoordinates.hopfSpecIso U) hU)
  exact (UnitriangularCoefficients.mk (n := n) M hcomul hcounit hgen hdiag hlow).exists_expCoordinates

end Langlands.GroupScheme.Unipotent
