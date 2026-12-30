import Langlands.Stabilization.Singular.IntegralJordanProof
import Langlands.GroupScheme.BoundedSubgroupStableLatticeProof
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.BruhatTits.RationalPoints.BoundedSetOperations
import Langlands.BaseChange.WeylDiscriminantTopology
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # The unit coefficient and the fixed space of the tame part -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel Matrix WithZeroTopology
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

namespace Langlands.Stabilization.Geometric.Descent
open GroupScheme CharZeroLocalField KazhdanPatterson

section Residue

variable {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]

/-- Subtracting the identity after a power of Frobenius preserves the shifted
characteristic polynomial over a finite field. -/
private theorem residue_shift {E : Type*} [Field E] [Fintype E] (A : Matrix ι₀ ι₀ E) (n : ℕ) :
    (A ^ (Fintype.card E ^ n) - 1).charpoly = (A - 1).charpoly := by
  have hpow : (A ^ (Fintype.card E ^ n)).charpoly = A.charpoly := by
    induction n with
    | zero => rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ, pow_mul, FiniteField.Matrix.charpoly_pow_card, ih]
  have hsub (B : Matrix ι₀ ι₀ E) : (B - 1).charpoly = B.charpoly.comp (Polynomial.X + 1) := by
    simpa only [map_one] using Matrix.charpoly_sub_scalar B 1
  rw [hsub, hsub, hpow]

private theorem coeff_shift_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix ι₀ ι₀ R) (n d : ℕ) :
    f ((A ^ n - 1).charpoly.coeff d) = ((A.map f) ^ n - 1).charpoly.coeff d := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, ← RingHom.mapMatrix_apply,
    map_sub, map_pow, map_one, RingHom.mapMatrix_apply]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- An integral endomorphism has a unit coefficient after any iterated residue-cardinality
power whenever it had that unit coefficient initially. -/
private theorem shift_unit_pow (A : Matrix ι₀ ι₀ 𝒪[F]) (d n : ℕ)
    (h : IsUnit ((A - 1).charpoly.coeff d)) :
    IsUnit ((A ^ (Nat.card 𝓀[F] ^ n) - 1).charpoly.coeff d) := by
  let := Fintype.ofFinite 𝓀[F]
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, coeff_shift_map, Nat.card_eq_fintype_card,
    residue_shift]
  have hh := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h
  have hmap := coeff_shift_map (IsLocalRing.residue 𝒪[F]) A 1 d
  rw [pow_one, pow_one] at hmap
  rwa [← hmap]

/-- Work in a basis of the stable lattice, then extend the basis to the field. -/
private theorem lattice_shift_unit {V : Type*} [AddCommGroup V] [Module F V] [Module 𝒪[F] V]
    [IsScalarTower 𝒪[F] F V] [Module.Finite F V]
    (Λ : Submodule 𝒪[F] V) [Λ.IsLattice F]
    (f : Module.End F V) (hf : ∀ v ∈ Λ, f v ∈ Λ) (d n : ℕ)
    (hd : ValuativeRel.valuation F ((f - 1).charpoly.coeff d) = 1) :
    ValuativeRel.valuation F ((f ^ (Nat.card 𝓀[F] ^ n) - 1).charpoly.coeff d) = 1 := by
  classical
  let b := Module.Free.chooseBasis 𝒪[F] Λ
  let B := b.extendOfIsLattice F
  let g : Λ →ₗ[𝒪[F]] Λ := (f.restrictScalars 𝒪[F]).restrict hf
  let A := LinearMap.toMatrix b b g
  have hmat : LinearMap.toMatrix B B f = A.map (algebraMap 𝒪[F] F) := by
    ext i j
    unfold A
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
      Module.Basis.extendOfIsLattice_apply]
    let v := g (b j)
    change B.repr (v : V) i = algebraMap 𝒪[F] F (b.repr v i)
    have hv : (v : V) = ∑ l, algebraMap 𝒪[F] F (b.repr v l) • B l := by
      calc (v : V) = ((∑ l, b.repr v l • b l : Λ) : V) := by rw [b.sum_repr v]
           _ = _ := by
            rw [Submodule.coe_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Submodule.coe_smul_of_tower, Module.Basis.extendOfIsLattice_apply, algebraMap_smul]
    rw [hv, B.repr_sum_self]
  have hiff (m : ℕ) : ValuativeRel.valuation F ((f ^ m - 1).charpoly.coeff d) = 1 ↔
      IsUnit ((A ^ m - 1).charpoly.coeff d) := by
    rw [← LinearMap.charpoly_toMatrix _ B, map_sub, LinearMap.toMatrix_one,
      ← LinearMap.toMatrix_pow, hmat, ← coeff_shift_map]
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation F))).symm
  apply (hiff _).mpr
  apply shift_unit_pow
  simpa only [pow_one] using (hiff 1).mp (by rwa [pow_one])

end Residue

section Limit

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}

/-- If a limit of iterated residue-cardinality powers of a semisimple matrix has
nonzero shifted coefficient at the old trailing degree, no new fixed vector appears. -/
private theorem same_kernel_of_limit [T2Space F]
    (A B : Matrix (Fin n) (Fin n) F) (e : ℕ → ℕ)
    (ht : Tendsto (fun j => A ^ e j) atTop (𝓝 B))
    (hss : Module.End.IsSemisimple A.toLin')
    (hd : (B - 1).charpoly.coeff (A - 1).charpoly.natTrailingDegree ≠ 0) :
    LinearMap.ker (A.toLin' - 1) = LinearMap.ker (B.toLin' - 1) := by
  have le : LinearMap.ker (A.toLin' - 1) ≤ LinearMap.ker (B.toLin' - 1) := by
    intro v hv
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      Matrix.toLin'_apply] at hv ⊢
    have hpow (m : ℕ) : (A ^ m) *ᵥ v = v := by
      induction m with
      | zero => rw [pow_zero, Matrix.one_mulVec]
      | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]
    have hc : Continuous (fun X : Matrix (Fin n) (Fin n) F => X *ᵥ v) :=
      continuous_id.matrix_mulVec continuous_const
    exact tendsto_nhds_unique ((hc.tendsto B).comp ht)
      (by simpa only [Function.comp_def, hpow] using (tendsto_const_nhds (f := atTop (α := ℕ)) (x := v)))
  have hsem : Module.End.IsSemisimple (A.toLin' - 1) := by
    rw [← map_one (algebraMap F (Module.End F (Fin n → F))),
      Module.End.isSemisimple_sub_algebraMap_iff]
    exact hss
  have hfin (X : Matrix (Fin n) (Fin n) F) :
      Module.finrank F (Module.End.maxGenEigenspace (X.toLin' - 1) 0) = (X - 1).charpoly.natTrailingDegree := by
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq, ← Matrix.charpoly_toLin', map_sub,
      Matrix.toLin'_one]
    rfl
  have hadd := hfin A
  rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hsem).maxGenEigenspace_eq_eigenspace,
    Module.End.eigenspace_zero] at hadd
  apply Submodule.eq_of_le_of_finrank_le le
  rw [hadd, ← Module.End.eigenspace_zero]
  exact (Submodule.finrank_mono Module.End.eigenspace_le_maxGenEigenspace).trans
    ((hfin B).le.trans (Polynomial.natTrailingDegree_le_of_ne_zero hd))

/-- On any representation of a compact subgroup, the unit coefficient of the shifted
characteristic polynomial identifies the fixed spaces of a semisimple point and its
topological finite-order part. -/
theorem matrix_fixed_space_tame {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (ρ : MatrixRepresentation G (Fin n))
    (K : Subgroup (rationalPoints G)) (g s u : rationalPoints G) (hg : g ∈ K)
    (hss : Module.End.IsSemisimple (ρ.rationalMatrix g).val.toLin')
    (hd : ValuativeRel.valuation F (((ρ.rationalMatrix g).val - 1).charpoly.trailingCoeff) = 1) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    IsCompact (K : Set (rationalPoints G)) →
    IsTopologicalJordanDecomposition (residueChar F) g s u →
    LinearMap.ker ((ρ.rationalMatrix g).val.toLin' - 1) =
      LinearMap.ker ((ρ.rationalMatrix s).val.toLin' - 1) := by
  intro hK h
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let := LocalGalois.localNormedField F
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨Λ, hΛ, hact⟩ := boundedSubgroupStableLattice F G n ρ K
    (isAlgebraicallyBounded_of_isCompact hK)
  let A := (ρ.rationalMatrix g).val
  let B := (ρ.rationalMatrix s).val
  let d := (A - 1).charpoly.natTrailingDegree
  have hlin (X : Matrix (Fin n) (Fin n) F) : (X.toLin' - 1).charpoly = (X - 1).charpoly := by
    rw [← Matrix.charpoly_toLin', map_sub, Matrix.toLin'_one]
    rfl
  have hu (j : ℕ) : ValuativeRel.valuation F ((A ^ (Nat.card 𝓀[F] ^ j) - 1).charpoly.coeff d) = 1 := by
    have h0 : ValuativeRel.valuation F ((A.toLin' - 1).charpoly.coeff d) = 1 := by
      rw [hlin]
      exact hd
    have h1 := lattice_shift_unit Λ A.toLin' (hact g hg) d j h0
    rwa [← Matrix.toLin'_pow, hlin] at h1
  obtain ⟨m, hm, hpm, hsm⟩ := h.2.2.1
  let := Fintype.ofFinite 𝓀[F]
  let : CharP 𝓀[F] (residueChar F) := ringChar.charP _
  obtain ⟨⟨f, hf⟩, _, hq⟩ := FiniteField.card 𝓀[F] (residueChar F)
  let e (j : ℕ) := Nat.card 𝓀[F] ^ (m.totient * j)
  have he (j : ℕ) : e j = residueChar F ^ (m.totient * (f * j)) := by
    unfold e
    rw [Nat.card_eq_fintype_card, hq, ← pow_mul]
    exact congrArg (fun i : ℕ => residueChar F ^ i) (Nat.mul_left_comm f m.totient j)
  have ht : Tendsto (fun j => g ^ e j) atTop (𝓝 s) := by
    simp only [he]
    exact (h.tendsto_part (residueChar_prime F).pos hm hpm hsm).comp
      (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j hf) tendsto_id)
  have ht' : Tendsto (fun j => A ^ e j) atTop (𝓝 B) := by
    simpa only [Function.comp_def, MatrixRepresentation.rationalMatrixContinuousMap_apply,
      map_pow, Units.val_pow_eq_pow_val, A, B] using
      ((ρ.rationalMatrixContinuousMap.continuous.tendsto s).comp ht)
  apply same_kernel_of_limit A B e ht' hss
  have hc : Continuous (fun X : Matrix (Fin n) (Fin n) F => (X - 1).charpoly.coeff d) :=
    (Langlands.BaseChange.continuous_matrix_charpoly_coeff d).comp (continuous_id.sub continuous_const)
  have hclosed : IsClosed {z : F | ValuativeRel.valuation F z = 1} :=
    isClosed_eq IsValuativeTopology.continuous_valuation continuous_const
  have hval : ValuativeRel.valuation F ((B - 1).charpoly.coeff d) = 1 :=
    hclosed.mem_of_tendsto ((hc.tendsto B).comp ht') (Eventually.of_forall fun j => hu (m.totient * j))
  intro hzero
  change (B - 1).charpoly.coeff d = 0 at hzero
  rw [hzero, map_zero] at hval
  exact zero_ne_one hval

end Limit
end Langlands.Stabilization.Geometric.Descent
