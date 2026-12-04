import Langlands.BaseChange.AuxiliaryTraceDuality
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The inducing group and its principal congruence subgroup

Over a nonarchimedean local field `K` with ring of integers `O` and uniformizer `ϖ`, for
`ζ ∈ M_n(O)` and `a ≥ 1`, this module introduces

* `principalCongruence ϖ a`: the matrices `g ∈ GL_n(O)` with `g ≡ 1` modulo `ϖ^a`, as a compact
  open subgroup of `GL_n(K)` contained in `inducingCore`;
* `polyUnits ζ`: the invertible matrices of `GL_n(O)` lying in the `O`-algebra `O[ζ]`, a
  commutative subgroup;
* `inducingGroup ζ hϖ a`: the products of scalars of `Kˣ` and `inducingCore`.

It shows that `inducingCore` is the product of `polyUnits ζ` and `principalCongruence ϖ a`.
These are the groups `O[ζ]^× K_a` and `K^× O[ζ]^× K_a` of Henniart–Herb, Appendix A.1
(printed p. 185).
-/

noncomputable section

open Polynomial ValuativeRel Topology

namespace Langlands.BaseChange.ResidueRigidity

universe u v

section Adjoin

variable {R : Type*} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]

/-- The inverse of an invertible matrix lies in the algebra it generates (Cayley–Hamilton). -/
theorem inv_mem_adjoin_of_isUnit {M : Matrix n n R} (hM : IsUnit M) :
    ((hM.unit⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) ∈ Algebra.adjoin R {M} := by
  set χ := M.charpoly
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM
  have hc0 : IsUnit (χ.coeff 0) := by
    have h := Matrix.det_eq_sign_charpoly_coeff M
    rw [h] at hdet
    exact (IsUnit.mul_iff.1 hdet).2
  set q := aeval M χ.divX
  have hCH : M * q = -algebraMap R (Matrix n n R) (χ.coeff 0) := by
    have h1 := Matrix.aeval_self_charpoly M
    have h2 := congrArg (aeval M) (Polynomial.X_mul_divX_add χ)
    rw [h1, map_add, map_mul, aeval_X, aeval_C] at h2
    exact eq_neg_of_add_eq_zero_left h2
  set c' : R := ((hc0.unit⁻¹ : Rˣ) : R)
  have hc' : c' * χ.coeff 0 = 1 := by
    have := hc0.unit.inv_mul
    rwa [IsUnit.unit_spec] at this
  set W := -(algebraMap R (Matrix n n R) c' * q)
  have hW : M * W = 1 := by
    have hcomm : M * algebraMap R (Matrix n n R) c' = algebraMap R (Matrix n n R) c' * M :=
      (Algebra.commutes c' M).symm
    calc M * W = -(algebraMap R (Matrix n n R) c' * (M * q)) := by
          simp only [W, mul_neg, ← mul_assoc, hcomm]
      _ = algebraMap R (Matrix n n R) (c' * χ.coeff 0) := by
          rw [hCH, mul_neg, neg_neg, map_mul]
      _ = 1 := by rw [hc', map_one]
  have heq : ((hM.unit⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) = W :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact hW)
  rw [heq]
  exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (aeval_mem_adjoin_singleton _ _))

end Adjoin

section LocalField

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {n : Type v} [Fintype n] [DecidableEq n]

theorem isOpen_ker_levelIdeal {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) :
    IsOpen ((Matrix.GeneralLinearGroup.map (n := n)
      (Ideal.Quotient.mk (levelIdeal ϖ a))).ker : Set (Matrix.GeneralLinearGroup n 𝒪[K])) := by
  have hI : IsOpen ((levelIdeal ϖ a : Ideal 𝒪[K]) : Set 𝒪[K]) := by
    rw [levelIdeal_eq hϖ]
    exact IsLocalRing.isOpen_maximalIdeal_pow 𝒪[K] a
  have hset : ((Matrix.GeneralLinearGroup.map (n := n)
      (Ideal.Quotient.mk (levelIdeal ϖ a))).ker : Set (Matrix.GeneralLinearGroup n 𝒪[K])) =
      ⋂ i, ⋂ j, {g : Matrix.GeneralLinearGroup n 𝒪[K] |
        g i j - (1 : Matrix n n 𝒪[K]) i j ∈ levelIdeal ϖ a} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h i j
      have := congrArg (fun x : Matrix.GeneralLinearGroup n (𝒪[K] ⧸ levelIdeal ϖ a) => x i j) h
      rw [← Ideal.Quotient.eq]
      simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply] using this
    · intro h
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      have := (Ideal.Quotient.eq).2 (h i j)
      simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply] using this
  rw [hset]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => hI.preimage (by fun_prop)

/-- The principal congruence subgroup `K_a` of `GL_n(K)`: the image in `GL_n(K)` of the kernel
of reduction `GL_n(O) → GL_n(O/ϖ^a)`. For `a ≥ 1` it is `1 + ϖ^a M_n(O)`; for `a = 0` it is
`GL_n(O)`. -/
def principalCongruence {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) :
    OpenSubgroup (Matrix.GeneralLinearGroup n K) where
  toSubgroup := (Matrix.GeneralLinearGroup.map (n := n)
    (Ideal.Quotient.mk (levelIdeal ϖ a))).ker.map integralMap
  isOpen' := isOpenEmbedding_integralMap.isOpenMap _ (isOpen_ker_levelIdeal hϖ a)

theorem principalCongruence_le_inducingCore (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) (a : ℕ) :
    (principalCongruence (n := n) hϖ a : Subgroup (Matrix.GeneralLinearGroup n K)) ≤
      inducingCore ζ hϖ a :=
  Subgroup.map_mono (ker_le_inducingIntegral ζ _)

theorem isCompact_principalCongruence {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) :
    IsCompact (principalCongruence (n := n) hϖ a : Set (Matrix.GeneralLinearGroup n K)) := by
  have : T2Space K := by
    let := IsTopologicalAddGroup.rightUniformSpace K
    have := isUniformAddGroup_of_addCommGroup (G := K)
    infer_instance
  have : CompactSpace (Matrix n n 𝒪[K]) := inferInstanceAs (CompactSpace (n → n → 𝒪[K]))
  have hclosed := (Matrix.GeneralLinearGroup.map (n := n)
    (Ideal.Quotient.mk (levelIdeal ϖ a))).ker.isClosed_of_isOpen (isOpen_ker_levelIdeal hϖ a)
  exact hclosed.isCompact.image (Continuous.generalLinearGroup_map continuous_subtype_val)

/-- The invertible elements of the `O`-algebra generated by `ζ`, as a subgroup of `GL_n(K)`. -/
def polyUnits (ζ : Matrix n n 𝒪[K]) : Subgroup (Matrix.GeneralLinearGroup n K) :=
  ((Algebra.adjoin 𝒪[K] {ζ}).toSubmonoid.units).map integralMap

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem polyUnits_comm (ζ : Matrix n n 𝒪[K]) {x y : Matrix.GeneralLinearGroup n K}
    (hx : x ∈ polyUnits ζ) (hy : y ∈ polyUnits ζ) : x * y = y * x := by
  obtain ⟨x', hx', rfl⟩ := Subgroup.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := Subgroup.mem_map.1 hy
  rw [← map_mul, ← map_mul]
  congr 1
  apply Units.ext
  have hx1 := ((Submonoid.mem_units_iff _ _).1 hx').1
  have hy1 := ((Submonoid.mem_units_iff _ _).1 hy').1
  change (x' : Matrix n n 𝒪[K]) ∈ Algebra.adjoin 𝒪[K] {ζ} at hx1
  change (y' : Matrix n n 𝒪[K]) ∈ Algebra.adjoin 𝒪[K] {ζ} at hy1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx1 hy1
  obtain ⟨p, hp⟩ := hx1
  obtain ⟨q, hq⟩ := hy1
  rw [Units.val_mul, Units.val_mul, ← hp, ← hq]
  exact ((Commute.all p q).map (aeval ζ)).eq

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem map_mem_residueAdjoin_of_mem_adjoin {ζ A : Matrix n n 𝒪[K]} (I : Ideal 𝒪[K])
    (hA : A ∈ Algebra.adjoin 𝒪[K] {ζ}) :
    A.map (Ideal.Quotient.mk I) ∈ residueAdjoin ζ I := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA
  obtain ⟨p, rfl⟩ := hA
  change (aeval ζ p).map (Ideal.Quotient.mk I) ∈ _
  rw [show (aeval ζ p).map (Ideal.Quotient.mk I) = aeval (ζ.map (Ideal.Quotient.mk I))
    (p.map (Ideal.Quotient.mk I)) from map_aeval_ringHom _ ζ p]
  exact Polynomial.aeval_mem_adjoin_singleton _ _

theorem polyUnits_le_inducingCore (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (a : ℕ) : polyUnits ζ ≤ inducingCore ζ hϖ a := by
  intro x hx
  obtain ⟨x', hx', rfl⟩ := Subgroup.mem_map.1 hx
  refine (mem_inducingCore ζ hϖ a x').2 ((mem_inducingIntegral ζ _ x').2 ⟨?_, ?_⟩)
  · exact map_mem_residueAdjoin_of_mem_adjoin _ ((Submonoid.mem_units_iff _ _).1 hx').1
  · exact map_mem_residueAdjoin_of_mem_adjoin _ ((Submonoid.mem_units_iff _ _).1 hx').2

/-- `inducingCore = O[ζ]^× K_a`. -/
theorem exists_polyUnits_mul_of_mem_inducingCore (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) {a : ℕ} (ha : 1 ≤ a) {k : Matrix.GeneralLinearGroup n K}
    (hk : k ∈ inducingCore ζ hϖ a) :
    ∃ c ∈ polyUnits ζ, ∃ k' ∈ principalCongruence (n := n) hϖ a, k = c * k' := by
  classical
  have hR := residueData_of_irreducible hϖ
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hk
  have hg1 := ((mem_inducingIntegral ζ _ g).1 hg).1
  rw [residueAdjoin, Algebra.adjoin_singleton_eq_range_aeval] at hg1
  obtain ⟨p, hp⟩ := hg1
  obtain ⟨R, hRp⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  set c₀ : Matrix n n 𝒪[K] := aeval ζ R with hc₀
  have hmapc : c₀.map (Ideal.Quotient.mk (levelIdeal ϖ a)) =
      (g : Matrix n n 𝒪[K]).map (Ideal.Quotient.mk (levelIdeal ϖ a)) := by
    rw [hc₀, map_aeval_ringHom, hRp]
    exact hp
  obtain ⟨B, hB⟩ := (map_eq_zero_iff_exists_smul a ((g : Matrix n n 𝒪[K]) - c₀)).1 (by
    rw [Matrix.map_sub _ (map_sub _), hmapc, sub_self])
  have hres : c₀.map (IsLocalRing.residue 𝒪[K]) =
      (g : Matrix n n 𝒪[K]).map (IsLocalRing.residue 𝒪[K]) := by
    have h0 := map_smul_pow_eq_zero hR ha B
    rw [← hB, Matrix.map_sub _ (map_sub _), sub_eq_zero] at h0
    exact h0.symm
  have hc₀u : IsUnit c₀ := isUnit_of_isUnit_map hR (by
    rw [hres]
    exact g.isUnit.map (IsLocalRing.residue 𝒪[K]).mapMatrix)
  set c : Matrix.GeneralLinearGroup n 𝒪[K] := hc₀u.unit
  have hcadj : c ∈ (Algebra.adjoin 𝒪[K] {ζ}).toSubmonoid.units := by
    rw [Submonoid.mem_units_iff]
    refine ⟨?_, ?_⟩
    · change (c : Matrix n n 𝒪[K]) ∈ Algebra.adjoin 𝒪[K] {ζ}
      rw [IsUnit.unit_spec]
      exact aeval_mem_adjoin_singleton _ _
    · change ((hc₀u.unit⁻¹ : (Matrix n n 𝒪[K])ˣ) : Matrix n n 𝒪[K]) ∈
        Algebra.adjoin 𝒪[K] {ζ}
      have h1 := inv_mem_adjoin_of_isUnit hc₀u
      refine Algebra.adjoin_le ?_ h1
      rintro _ rfl
      exact aeval_mem_adjoin_singleton _ _
  refine ⟨integralMap c, Subgroup.mem_map_of_mem _ hcadj, integralMap (c⁻¹ * g), ?_, ?_⟩
  · refine Subgroup.mem_map_of_mem _ ?_
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    apply Units.ext
    change c₀.map (Ideal.Quotient.mk (levelIdeal ϖ a)) =
      (g : Matrix n n 𝒪[K]).map (Ideal.Quotient.mk (levelIdeal ϖ a))
    exact hmapc
  · rw [← map_mul, mul_inv_cancel_left]

/-- The inducing group `Kˣ · inducingCore`. -/
def inducingGroup (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup n K) where
  carrier := {g | ∃ z : Kˣ, ∃ k ∈ inducingCore ζ hϖ a,
    g = Matrix.GeneralLinearGroup.scalar n z * k}
  mul_mem' := by
    rintro _ _ ⟨z₁, k₁, hk₁, rfl⟩ ⟨z₂, k₂, hk₂, rfl⟩
    refine ⟨z₁ * z₂, k₁ * k₂, (inducingCore ζ hϖ a).mul_mem hk₁ hk₂, ?_⟩
    rw [map_mul, mul_assoc, ← mul_assoc k₁, (Matrix.GeneralLinearGroup.scalar_commute z₂ k₁).symm]
    group
  one_mem' := ⟨1, 1, (inducingCore ζ hϖ a).one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨z, k, hk, rfl⟩
    refine ⟨z⁻¹, k⁻¹, (inducingCore ζ hϖ a).inv_mem hk, ?_⟩
    rw [mul_inv_rev, map_inv]
    exact (Commute.inv_inv (Matrix.GeneralLinearGroup.scalar_commute z k : Commute _ _)).eq.symm

theorem inducingCore_le_inducingGroup (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (a : ℕ) : (inducingCore ζ hϖ a : Subgroup (Matrix.GeneralLinearGroup n K)) ≤
      inducingGroup ζ hϖ a :=
  fun k hk => ⟨1, k, hk, by simp⟩

theorem isOpen_inducingGroup (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) :
    IsOpen (inducingGroup ζ hϖ a : Set (Matrix.GeneralLinearGroup n K)) :=
  Subgroup.isOpen_mono (inducingCore_le_inducingGroup ζ hϖ a) (inducingCore ζ hϖ a).isOpen

end LocalField

end Langlands.BaseChange.ResidueRigidity
