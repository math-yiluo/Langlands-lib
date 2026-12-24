import Langlands.Endoscopy.Weighted.AdjointCurveCorrection
import Langlands.GroupScheme.Reductive.PinnedRigidityReduction
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Absolute.SplitRootSubgroupProof
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Reductive.AdjointWeightBasis
import Langlands.GroupScheme.MatrixRepresentation.AdditiveInvariantSubspaces

/-! # Root curves of prescribed height and parameter degree -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.Ngo
open scoped Polynomial
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Langlands.Endoscopy.Weighted.AdjointCurve

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "Ga" => VectorGroup.groupScheme (CommRingCat.of k) 1
local notation "K" => CommAlgCat.of k k
local notation "D" => CommAlgCat.of k (DualNumber k)

private theorem affinePoint_naturality {A B : CommAlgCat.{u} k}
    (f : A ⟶ B) (t : Fin 1 → A) :
    (algSpec (.of k)).map f.op ≫
        VectorGroup.affinePoint (R := .of k) A t =
      VectorGroup.affinePoint (R := .of k) B (fun i => f.hom (t i)) := by
  unfold VectorGroup.affinePoint
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  apply MvPolynomial.algHom_ext
  intro i
  simp only [unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp,
    CommAlgCat.hom_ofHom, AlgHom.comp_apply, MvPolynomial.aeval_X]

private theorem fst_zero (t : Fin 1 → DualNumber k)
    (ht : Lie.reduction Ga (VectorGroup.affinePoint (R := .of k) D t) = 1) :
    (t 0).fst = 0 := by
  rw [Lie.reduction, Lie.affineMap_apply, affinePoint_naturality] at ht
  have h := congrArg (Corepresented.affinePointsEquiv (VectorGroup.functor (.of k) 1)
    (VectorGroup.corepresentableBy (.of k) 1) K) ht
  rw [VectorGroup.affinePointsEquiv_affinePoint, map_one] at h
  exact congrArg (fun z : Multiplicative (Fin 1 → k) => z.toAdd 0) h

private theorem weight_iff {d : ℕ} (C : Lie.FiniteCoordinates G d)
    (β : characterLattice p.torus) (v : Additive (lieKernel G k)) :
    v ∈ weightSpace p.inclusion β ↔
      C.equiv K v ∈ p.representationWeightSpace (Lie.adjointRepresentation C) β := by
  rw [p.mem_representationWeightSpace_iff_affine]
  have h (A : CommAlgCat.{u} k) (t : GroupScheme.affinePoints p.torus.toGrp A) :
      adjoint G A (t ≫ p.inclusion.hom.hom) (lieKernelMapLinear G (Algebra.ofId k A) v) =
          (Lie.characterValue β t : A) • lieKernelMapLinear G (Algebra.ofId k A) v ↔
      (Lie.adjointRepresentation C).affineAction A (t ≫ p.inclusion.hom.hom)
          (fun i => algebraMap k A (C.equiv K v i)) =
        (Lie.characterValue β t : A) • (fun i => algebraMap k A (C.equiv K v i)) := by
    have he : C.equiv A (lieKernelMapLinear G (Algebra.ofId k A) v) =
        fun i => algebraMap k A (C.equiv K v i) :=
      C.naturality (CommAlgCat.ofHom (Algebra.ofId k A)) v
    rw [← he, Lie.adjointRepresentation_affineAction, ← LinearEquiv.map_smul,
      (C.equiv A).injective.eq_iff]
  exact ⟨fun hv A t => (h A t).mp (hv A t), fun hv A _ _ t =>
    (h (.of k A) t).mpr (hv (.of k A) t)⟩



private theorem tangent_parameter (Y : lieKernel Ga k) :
    ∃ c : k, VectorGroup.affinePoint (R := .of k) D
      (fun _ : Fin 1 => TrivSqZeroExt.inr c) = Y.val := by
  obtain ⟨t, ht⟩ := VectorGroup.affinePoint_surjective (R := .of k) (d := 1) D Y.val
  have ht0 := fst_zero (k := k) t (by rw [ht]; exact Y.property)
  refine ⟨(t 0).snd, ?_⟩
  rw [← ht]
  congr 1
  funext i
  rw [Subsingleton.elim i 0]
  exact TrivSqZeroExt.ext ht0.symm rfl

open MatrixRepresentation.AdditiveDividedPowers MatrixRepresentation.AdditiveFixedVectors
  MatrixRepresentation.AdditiveInvariantSubspaces
open GradedNilpotent ContractedAdNilpotence


local notation "V" => Additive (lieKernel G k)
local notation "E" => Module.End k V

/-- A common summation bound valid at scalar and infinitesimal points. -/
private theorem expansion {d : ℕ} (ρ : MatrixRepresentation Ga (Fin d))
    (N : ℕ) (hN : 1 < N) (hz : ∀ m ≥ N, dividedPower ρ m = 0)
    (v : Fin d → k) (A : CommAlgCat.{u} k) (t : A) (ℓ : A →ₗ[k] k) :
    (fun i => ℓ (ρ.affineAction A
        (VectorGroup.affinePoint (R := .of k) A (fun _ : Fin 1 => t))
        (fun j => algebraMap k A (v j)) i)) =
      ∑ m ∈ Finset.range N, ℓ (t ^ m) • dividedPower ρ m v := by
  rw [affineAction_eq_aeval_polynomialOrbit]
  funext i
  have hd : (polynomialOrbit ρ v i).natDegree < N := by
    have h : (polynomialOrbit ρ v i).natDegree ≤ N-1 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      rw [polynomialOrbit_coeff, hz m (by omega)]
      rfl
    omega
  change ℓ (Polynomial.aeval t (polynomialOrbit ρ v i)) = _
  rw [(polynomialOrbit ρ v i).as_sum_range_C_mul_X_pow' hd]
  have hs (c : k) (a : A) : ℓ (algebraMap k A c * a) = c * ℓ a := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polynomialOrbit_coeff]
  apply Finset.sum_congr rfl
  intro m _
  exact mul_comm _ _

private theorem linearTerm {d : ℕ} (ρ : MatrixRepresentation Ga (Fin d))
    (v : Fin d → k) (c : k) :
    (fun i => (ρ.affineAction D
      (VectorGroup.affinePoint (R := .of k) D (fun _ : Fin 1 => TrivSqZeroExt.inr c))
      (fun j => algebraMap k (DualNumber k) (v j)) i).snd) = c • dividedPower ρ 1 v := by
  obtain ⟨N, hz⟩ := dividedPower_eventually_zero ρ
  have h := expansion ρ (N+2) (by omega) (fun m hm => hz m (by omega)) v D
    (TrivSqZeroExt.inr c) (TrivSqZeroExt.sndHom k k)
  refine h.trans ?_
  change ∑ m ∈ Finset.range (N+2), ((TrivSqZeroExt.inr c : DualNumber k)^m).snd •
    dividedPower ρ m v = _
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)), pow_one,
    TrivSqZeroExt.snd_inr]
  intro m _ hm
  rcases m with _ | _ | m
  · simp
  · exact (hm rfl).elim
  · rw [pow_succ, pow_succ, mul_assoc, TrivSqZeroExt.inr_mul_inr, mul_zero, TrivSqZeroExt.snd_zero, zero_smul]

variable {d : ℕ}

private def operator (C : Lie.FiniteCoordinates G d) (x : Ga ⟶ G) (c : k) (i : ℕ) : E :=
  (C.equiv K).symm.conj (c ^ i • dividedPower ((Lie.adjointRepresentation C).restrict x) i)

private theorem operator_apply (C : Lie.FiniteCoordinates G d) (x : Ga ⟶ G)
    (c : k) (i : ℕ) (v : V) :
    C.equiv K (operator C x c i v) = c ^ i • dividedPower
      ((Lie.adjointRepresentation C).restrict x) i (C.equiv K v) := by
  rw [operator, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_symm, LinearMap.smul_apply]

private theorem operator_mul (C : Lie.FiniteCoordinates G d) (x : Ga ⟶ G)
    (c : k) (i : ℕ) : operator C x c 1 * operator C x c i = (i+1) • operator C x c (i+1) := by
  apply LinearMap.ext
  intro v
  apply (C.equiv K).injective
  rw [Module.End.mul_apply, operator_apply, operator_apply, map_smul,
    ← Module.End.mul_apply, dividedPower_mul, Nat.add_comm 1, Nat.choose_one_right,
    LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul k, LinearMap.smul_apply,
    map_smul, operator_apply, smul_smul, pow_one, ← pow_succ', smul_comm]

private theorem operator_one [LocallyOfFiniteType G.X.hom] (C : Lie.FiniteCoordinates G d) (x : Ga ⟶ G)
    (c : k) (Y : lieKernel Ga k)
    (hc : VectorGroup.affinePoint (R := .of k) D
      (fun _ : Fin 1 => TrivSqZeroExt.inr c) = Y.val) :
    operator C x c 1 = LieAlgebra.ad k V (Additive.ofMul (Lie.targetMap x k Y)) := by
  apply LinearMap.ext
  intro v
  apply (C.equiv K).injective
  rw [operator_apply, pow_one, ← linearTerm, MatrixRepresentation.affineAction_restrict, hc]
  have he := Lie.equiv_lieKernelMapLinear_ofId C v
  change C.equiv D _ = (fun i => algebraMap k (DualNumber k) (C.equiv K v i)) at he
  rw [← he, Lie.adjointRepresentation_affineAction, LieAlgebra.ad_apply,
    ← Lie.adjointDifferentialLieHom_apply_bracket C]
  have h := Lie.equiv_adjoint_constant C v.toMul (Lie.targetMap x k Y)
  funext i
  refine (congrArg TrivSqZeroExt.snd (congrFun h i)).trans ?_
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  rfl

private theorem operator_grade (C : Lie.FiniteCoordinates G d) (x : Ga ⟶ G)
    (c : k) (j : p.rootIndex)
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root j))
    (i : ℕ) (r : ℤ) :
    principalGrade p r ≤ (principalGrade p (r + i * p.base.height j)).comap (operator C x c i) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  simp only [principalGrade_eq_weightSpace_positiveGm, SplitPinning.positiveGm,
    weightSpace_cocharacter_eq_iSup p.isSplitTorus]
  refine iSup_le fun β => iSup_le fun hβ => ?_
  intro v hv
  rw [Submodule.mem_comap]
  apply Submodule.mem_iSup_of_mem (β + i • p.rootDatum.root j)
  have he : latticePairing p.torus (β + i • p.rootDatum.root j) p.positiveCocharacter =
      p.positiveScale * (r + i * p.base.height j) := by
    rw [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hβ,
      p.latticePairing_root_positiveCocharacter, nsmul_eq_mul]
    ring
  apply Submodule.mem_iSup_of_mem he
  rw [weight_iff p C, operator_apply]
  exact Submodule.smul_mem _ _ (SplitPinning.dividedPower_mem_representationWeightSpace_of_equivariant
    (p := p) hx (Lie.adjointRepresentation C) i ((weight_iff p C β v).mp hv))

private theorem operator_raises (C : Lie.FiniteCoordinates G d) (x : Ga ⟶ G)
    (c : k) (j : p.rootIndex)
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root j))
    (n : ℕ) (hn : (n : ℤ) + 1 ≤ p.base.height j) (N : ℕ) :
    Raises p (stretch (operator C x c) n N) := by
  intro i m v hv
  rw [stretch, Polynomial.finsetSum_coeff, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro l _
  rw [Polynomial.coeff_monomial]
  split
  · rename_i he
    subst i
    suffices principalFiltration p m ≤ (principalFiltration p (m + ↑((n+1)*l))).comap
        (operator C x c l) from this hv
    apply iSup_le
    intro r
    refine (operator_grade p C x c j hx l r.1).trans (Submodule.comap_mono ?_)
    apply principalGrade_le_principalFiltration
    push_cast
    rw [mul_comm ((n : ℤ)+1)]
    exact add_le_add r.2 (mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg _))
  · rw [LinearMap.zero_apply]
    exact zero_mem _

private def point (x : Ga ⟶ G) (c : k) (n : ℕ) (a : k) : Lie.AffinePoints G k :=
  VectorGroup.affinePoint (R := .of k) K (fun _ : Fin 1 => c * a ^ (n+1)) ≫ x.hom.hom

omit [IsAffineHom G.X.hom] in
private theorem point_polynomial (x : Ga ⟶ G) (c : k) (n : ℕ) :
    IsPolynomialCurve (point x c n) := by
  refine ⟨VectorGroup.affinePoint (R := .of k) (CommAlgCat.of k k[X])
    (fun _ : Fin 1 => Polynomial.C c * Polynomial.X ^ (n+1)) ≫ x.hom.hom, ?_⟩
  intro a
  rw [Lie.affineMap_apply, ← Category.assoc, affinePoint_naturality]
  simp only [point, CommAlgCat.hom_ofHom, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]

  rfl

omit [IsAffineHom G.X.hom] in
private theorem point_zero (x : Ga ⟶ G) (c : k) (n : ℕ) : point x c n 0 = 1 := by
  unfold point
  rw [zero_pow (by omega : n+1 ≠ 0), mul_zero, show (fun _ : Fin 1 => (0 : k)) = 0 from rfl,
    VectorGroup.affinePoint_zero, MonObj.one_comp]

set_option synthInstance.maxHeartbeats 150000 in
private theorem action (C : Lie.FiniteCoordinates G d) (x : Ga ⟶ G) (c : k) (n N : ℕ)
    (hN : 1 < N) (hz : ∀ m ≥ N, dividedPower ((Lie.adjointRepresentation C).restrict x) m = 0)
    (a : k) : ev a (stretch (operator C x c) n N) = adjoint G k (point x c n a) := by
  apply LinearMap.ext
  intro v
  apply (C.equiv K).injective
  have h : ((Lie.adjointRepresentation C).restrict x).affineAction K
      (VectorGroup.affinePoint (R := .of k) K (fun _ : Fin 1 => c * a ^ (n+1))) (C.equiv K v) =
      ∑ m ∈ Finset.range N, (c * a ^ (n+1)) ^ m •
        dividedPower ((Lie.adjointRepresentation C).restrict x) m (C.equiv K v) :=
    expansion _ N hN hz (C.equiv K v) K _ (LinearMap.id : k →ₗ[k] k)
  rw [MatrixRepresentation.affineAction_restrict, Lie.adjointRepresentation_affineAction] at h
  rw [point, h, ev_stretch, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, map_smul, operator_apply, smul_smul, mul_pow, mul_comm]

set_option synthInstance.maxHeartbeats 150000 in
/-- The adjoint polynomial on a root curve `x(c T^(n+1))` raises the filtration
by the index of each term when the root has height at least `n+1`. -/
theorem root_curve (n : ℕ) (j : p.rootIndex) (hn : (n : ℤ)+1 ≤ p.base.height j)
    (w : V) (hw : w ∈ weightSpace p.inclusion (p.rootDatum.root j)) :
    ∃ (B : E[X]) (g : k → Lie.AffinePoints G k), Raises p B ∧
      Polynomial.derivative B = Polynomial.monomial n ((n+1) • LieAlgebra.ad k V w) * B ∧
      IsPolynomialCurve g ∧ g 0 = 1 ∧ ∀ a, ev a B = adjoint G k (g a) := by
  let := VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1
  let := p.isConnectedReductive.smooth
  let C := Lie.finiteCoordinates G
  have hj : p.rootDatum.root j ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self j
  obtain ⟨x, _, _, hx, hr⟩ := (splitRootSubgroup k G p.isConnectedReductive p.torus
    p.isSplitTorus p.inclusion p.isMaximalTorus _ hj).1
  rw [← hr] at hw
  obtain ⟨Y, rfl⟩ := hw
  obtain ⟨c, hc⟩ := tangent_parameter Y.toMul
  obtain ⟨N, hz⟩ := dividedPower_eventually_zero ((Lie.adjointRepresentation C).restrict x)
  refine ⟨stretch (operator C x c) n (N+2), point x c n, operator_raises p C x c j hx n hn _,
    ?_, point_polynomial x c n, point_zero x c n, action C x c n _ (by omega)
      (fun m hm => hz m (by omega))⟩
  have he : operator C x c (N+2) = 0 := by
    rw [operator, hz (N+2) (by omega), smul_zero, map_zero]
  rw [derivative_stretch _ _ _ he (operator_mul C x c), operator_one C x c Y.toMul hc]
  rfl

end Langlands.Endoscopy.Weighted.AdjointCurve
