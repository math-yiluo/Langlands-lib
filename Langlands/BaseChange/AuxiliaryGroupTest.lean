import Langlands.BaseChange.AuxiliarySupercuspidalCoefficient
import Langlands.BaseChange.AuxiliaryRegularElliptic
import Langlands.Representation.Hecke.CentralCharacterTest

/-!
# The auxiliary test on `GL_N(K)`

Let `K` be a nonarchimedean local field, `ζ ∈ GL_N(O)`, `a ≥ 1`, `J = Kˣ O[ζ]^× K_a` the
inducing group and `M = Kˣ K_a ≤ J`. The coset `S = ζ M` (`testSet`) and, for a character
`Λ` of `J`, the function `testFun Λ` equal to `Λ` on `S` and to `0` elsewhere, are the support
and the test function of this construction, which follows Henniart–Herb, *Automorphic
induction for GL(n)*, Appendix A.1–A.2 (printed pp. 185–186). The set printed there in A.2 is
`ζ U_{E'} K_a`, with `U_{E'}` the unit group of the unramified extension of degree `N`; the
scalar window `Kˣ` in place of `U_{E'}` is the choice made here. This module proves the
elementary properties of `S` and `testFun Λ`: description of `S`,
`S` inside the support set of the rigidity lemma, invariance under conjugation by `J`,
transformation under scalars, local constancy, compactness of the support modulo scalars,
regular ellipticity of the support, and the expansion into supercuspidal coefficients.
-/

noncomputable section

open ValuativeRel Polynomial Langlands.BushnellKutzko
open scoped Classical Pointwise

namespace Langlands.BaseChange.ResidueRigidity

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

section Test

variable (ζ : Matrix (Fin N) (Fin N) 𝒪[K]) (hζ : IsUnit ζ) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
  (a : ℕ)

/-- `ζ` as an element of `GL_N(K)`. -/
def zetaGL : GeneralLinear N K :=
  integralMap hζ.unit

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem zetaGL_val : ((zetaGL ζ hζ : GeneralLinear N K) : Matrix (Fin N) (Fin N) K) =
    ζ.map 𝒪[K].subtype :=
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem zetaGL_mem_polyUnits : zetaGL ζ hζ ∈ polyUnits ζ := by
  refine Subgroup.mem_map.2 ⟨hζ.unit, ?_, rfl⟩
  rw [Submonoid.mem_units_iff]
  exact ⟨Algebra.subset_adjoin rfl, inv_mem_adjoin_of_isUnit hζ⟩

theorem zetaGL_mem : zetaGL ζ hζ ∈ inducingGroup ζ hϖ a :=
  inducingCore_le_inducingGroup ζ hϖ a
    (polyUnits_le_inducingCore ζ hϖ a (zetaGL_mem_polyUnits ζ hζ))

/-- The subgroup `M = Kˣ K_a` of `J`. -/
abbrev levelSub : Subgroup (inducingGroup ζ hϖ a) :=
  (scalarMul (principalCongruence (n := Fin N) hϖ a :
    Subgroup (GeneralLinear N K))).subgroupOf (inducingGroup ζ hϖ a)

theorem principalCongruence_mem_levelSub (k : GeneralLinear N K)
    (hk : k ∈ principalCongruence (n := Fin N) hϖ a) :
    (⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : inducingGroup ζ hϖ a) ∈
      levelSub ζ hϖ a := by
  rw [Subgroup.mem_subgroupOf]
  exact le_scalarMul _ hk

theorem scalar_mem_levelSub (z : Kˣ) :
    (⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ : inducingGroup ζ hϖ a) ∈ levelSub ζ hϖ a := by
  rw [Subgroup.mem_subgroupOf]
  exact scalar_mem_scalarMul _ z

/-- The support `S = ζ M` of the test. -/
def testSet : Set (GeneralLinear N K) :=
  {g | ∃ hg : g ∈ inducingGroup ζ hϖ a,
    (QuotientGroup.mk (⟨g, hg⟩ : inducingGroup ζ hϖ a) : inducingGroup ζ hϖ a ⧸ levelSub ζ hϖ a) =
      QuotientGroup.mk (⟨zetaGL ζ hζ, zetaGL_mem ζ hζ hϖ a⟩ : inducingGroup ζ hϖ a)}

/-- The test `Λ · 1_S`. -/
def testFun (Λ : inducingGroup ζ hϖ a →* ℂˣ) : GeneralLinear N K → ℂ :=
  fun g => if hg : g ∈ inducingGroup ζ hϖ a then
    ((Λ ⟨g, hg⟩ : ℂˣ) : ℂ) *
      (fun q : inducingGroup ζ hϖ a ⧸ levelSub ζ hϖ a =>
        if q = QuotientGroup.mk (⟨zetaGL ζ hζ, zetaGL_mem ζ hζ hϖ a⟩ : inducingGroup ζ hϖ a)
        then (1 : ℂ) else 0) (QuotientGroup.mk (⟨g, hg⟩ : inducingGroup ζ hϖ a))
    else 0

theorem mem_testSet_iff (g : GeneralLinear N K) :
    g ∈ testSet ζ hζ hϖ a ↔ ∃ z : Kˣ, ∃ k ∈ principalCongruence (n := Fin N) hϖ a,
      g = zetaGL ζ hζ * (Matrix.GeneralLinearGroup.scalar (Fin N) z * k) := by
  constructor
  · rintro ⟨hg, heq⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at heq
    obtain ⟨z, k, hk, hzk⟩ := heq
    refine ⟨z⁻¹, k⁻¹, Subgroup.inv_mem _ hk, ?_⟩
    change g⁻¹ * zetaGL ζ hζ = _ at hzk
    have h1 : zetaGL ζ hζ = g * (Matrix.GeneralLinearGroup.scalar (Fin N) z * k) := by
      rw [← hzk]; group
    rw [map_inv, h1]
    have hc := Matrix.GeneralLinearGroup.scalar_commute z⁻¹ k⁻¹
    rw [map_inv] at hc
    calc g = g * (Matrix.GeneralLinearGroup.scalar (Fin N) z * k) *
          (k⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin N) z)⁻¹) := by group
      _ = _ := by rw [← hc]
  · rintro ⟨z, k, hk, rfl⟩
    have hmem : zetaGL ζ hζ * (Matrix.GeneralLinearGroup.scalar (Fin N) z * k) ∈
        inducingGroup ζ hϖ a :=
      (inducingGroup ζ hϖ a).mul_mem (zetaGL_mem ζ hζ hϖ a)
        ((inducingGroup ζ hϖ a).mul_mem (scalar_mem_inducingGroup ζ hϖ a z)
          (principalCongruence_le_inducingGroup ζ hϖ a hk))
    refine ⟨hmem, ?_⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    refine ⟨z⁻¹, k⁻¹, Subgroup.inv_mem _ hk, ?_⟩
    change (zetaGL ζ hζ * (Matrix.GeneralLinearGroup.scalar (Fin N) z * k))⁻¹ *
      zetaGL ζ hζ = _
    have hc := Matrix.GeneralLinearGroup.scalar_commute z⁻¹ k⁻¹
    rw [map_inv] at hc ⊢
    calc (zetaGL ζ hζ * (Matrix.GeneralLinearGroup.scalar (Fin N) z * k))⁻¹ * zetaGL ζ hζ =
        k⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin N) z)⁻¹ := by group
      _ = _ := hc.symm

theorem testFun_of_mem (Λ : inducingGroup ζ hϖ a →* ℂˣ) {g : GeneralLinear N K}
    (hg : g ∈ inducingGroup ζ hϖ a) :
    testFun ζ hζ hϖ a Λ g = ((Λ ⟨g, hg⟩ : ℂˣ) : ℂ) *
      (if (QuotientGroup.mk (⟨g, hg⟩ : inducingGroup ζ hϖ a) :
          inducingGroup ζ hϖ a ⧸ levelSub ζ hϖ a) =
        QuotientGroup.mk (⟨zetaGL ζ hζ, zetaGL_mem ζ hζ hϖ a⟩ : inducingGroup ζ hϖ a)
      then (1 : ℂ) else 0) := by
  simp only [testFun, hg, ↓reduceDIte]

theorem testFun_of_not_mem (Λ : inducingGroup ζ hϖ a →* ℂˣ) {g : GeneralLinear N K}
    (hg : g ∉ inducingGroup ζ hϖ a) : testFun ζ hζ hϖ a Λ g = 0 := by
  simp only [testFun, hg, ↓reduceDIte]

theorem testFun_ne_zero_iff (Λ : inducingGroup ζ hϖ a →* ℂˣ) (g : GeneralLinear N K) :
    testFun ζ hζ hϖ a Λ g ≠ 0 ↔ g ∈ testSet ζ hζ hϖ a := by
  constructor
  · intro h
    by_cases hg : g ∈ inducingGroup ζ hϖ a
    · rw [testFun_of_mem ζ hζ hϖ a Λ hg] at h
      refine ⟨hg, ?_⟩
      by_contra hne
      rw [ite_eq_right hne, mul_zero] at h
      exact h rfl
    · exact absurd (testFun_of_not_mem ζ hζ hϖ a Λ hg) h
  · rintro ⟨hg, heq⟩
    rw [testFun_of_mem ζ hζ hϖ a Λ hg, ite_eq_left heq, mul_one]
    exact Units.ne_zero _

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- An element of the kernel of reduction modulo `ϖ^a` is `1 + ϖ^a B`. -/
theorem exists_sub_one_eq_smul_of_mem_ker {k₀ : Matrix.GeneralLinearGroup (Fin N) 𝒪[K]}
    (hk₀ : k₀ ∈ (Matrix.GeneralLinearGroup.map (n := Fin N)
      (Ideal.Quotient.mk (levelIdeal ϖ a))).ker) :
    ∃ B : Matrix (Fin N) (Fin N) 𝒪[K], (k₀ : Matrix (Fin N) (Fin N) 𝒪[K]) - 1 = ϖ ^ a • B := by
  rw [MonoidHom.mem_ker] at hk₀
  refine (map_eq_zero_iff_exists_smul a ((k₀ : Matrix (Fin N) (Fin N) 𝒪[K]) - 1)).1 ?_
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  have := congrArg (fun x : Matrix.GeneralLinearGroup (Fin N) (𝒪[K] ⧸ levelIdeal ϖ a) =>
    (x : Matrix (Fin N) (Fin N) (𝒪[K] ⧸ levelIdeal ϖ a))) hk₀
  simp only [Matrix.GeneralLinearGroup.coe_one] at this
  rw [← this]
  exact sub_self _

/-- Elements of the support are `z ζ k₀` with `z ∈ Kˣ` and `k₀ ≡ 1` modulo `ϖ^a`. -/
theorem exists_eq_smul_of_mem_testSet {g : GeneralLinear N K} (hg : g ∈ testSet ζ hζ hϖ a) :
    ∃ (z : Kˣ) (k₀ : Matrix.GeneralLinearGroup (Fin N) 𝒪[K]) (B : Matrix (Fin N) (Fin N) 𝒪[K]),
      (g : Matrix (Fin N) (Fin N) K) =
        (z : K) • (ζ * (k₀ : Matrix (Fin N) (Fin N) 𝒪[K])).map 𝒪[K].subtype ∧
      (k₀ : Matrix (Fin N) (Fin N) 𝒪[K]) - 1 = ϖ ^ a • B := by
  obtain ⟨z, k, hk, rfl⟩ := (mem_testSet_iff ζ hζ hϖ a g).1 hg
  obtain ⟨k₀, hk₀, rfl⟩ := Subgroup.mem_map.1 hk
  obtain ⟨B, hB⟩ := exists_sub_one_eq_smul_of_mem_ker a hk₀
  refine ⟨z, k₀, B, ?_, hB⟩
  change ζ.map 𝒪[K].subtype * (Matrix.scalar (Fin N) (z : K) *
      (k₀ : Matrix (Fin N) (Fin N) 𝒪[K]).map 𝒪[K].subtype) =
    (z : K) • (ζ * (k₀ : Matrix (Fin N) (Fin N) 𝒪[K])).map 𝒪[K].subtype
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.mul_smul, Matrix.map_mul]

/-- The support set lies in the support set of the rigidity lemma. -/
theorem testSet_subset_supportSet {g : GeneralLinear N K} (hg : g ∈ testSet ζ hζ hϖ a) :
    g ∈ supportSet ζ ϖ a := by
  obtain ⟨z, k₀, B, hg, hB⟩ := exists_eq_smul_of_mem_testSet ζ hζ hϖ a hg
  refine ⟨z, ζ * k₀, 1, ζ * B, hg, ?_⟩
  calc ζ * (k₀ : Matrix (Fin N) (Fin N) 𝒪[K]) - ((1 : 𝒪[K]ˣ) : 𝒪[K]) • ζ =
      ζ * ((k₀ : Matrix (Fin N) (Fin N) 𝒪[K]) - 1) := by
        rw [Units.val_one, one_smul, mul_sub, mul_one]
    _ = ϖ ^ a • (ζ * B) := by rw [hB, Matrix.mul_smul]

section Conj

variable {a}

/-- Conjugation by `J` fixes cosets of `M`. -/
theorem mk_conj (ha : 1 ≤ a) (k x : inducingGroup ζ hϖ a) :
    (QuotientGroup.mk (k⁻¹ * x * k) : inducingGroup ζ hϖ a ⧸ levelSub ζ hϖ a) =
      QuotientGroup.mk x := by
  have hKM := principalCongruence_mem_levelSub ζ hϖ a
  let := normal_of_principalCongruence_le ζ hϖ ha (levelSub ζ hϖ a) hKM
  have hcomm := quotient_comm_of_principalCongruence_le ζ hϖ ha (levelSub ζ hϖ a) hKM
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    hcomm (QuotientGroup.mk k)⁻¹, mul_assoc, inv_mul_cancel, mul_one]

theorem conj_mem_testSet (ha : 1 ≤ a) {x k : GeneralLinear N K} (hx : x ∈ testSet ζ hζ hϖ a)
    (hk : k ∈ inducingGroup ζ hϖ a) : k⁻¹ * x * k ∈ testSet ζ hζ hϖ a := by
  obtain ⟨hxJ, heq⟩ := hx
  refine ⟨(inducingGroup ζ hϖ a).mul_mem ((inducingGroup ζ hϖ a).mul_mem
    ((inducingGroup ζ hϖ a).inv_mem hk) hxJ) hk, ?_⟩
  rw [← heq, ← mk_conj ζ hϖ ha ⟨k, hk⟩ ⟨x, hxJ⟩]
  rfl

theorem testFun_conj (ha : 1 ≤ a) (Λ : inducingGroup ζ hϖ a →* ℂˣ) (x : GeneralLinear N K)
    {k : GeneralLinear N K} (hk : k ∈ inducingGroup ζ hϖ a) :
    testFun ζ hζ hϖ a Λ (k⁻¹ * x * k) = testFun ζ hζ hϖ a Λ x := by
  by_cases hx : x ∈ inducingGroup ζ hϖ a
  · have hc : k⁻¹ * x * k ∈ inducingGroup ζ hϖ a :=
      (inducingGroup ζ hϖ a).mul_mem ((inducingGroup ζ hϖ a).mul_mem
        ((inducingGroup ζ hϖ a).inv_mem hk) hx) hk
    rw [testFun_of_mem ζ hζ hϖ a Λ hc, testFun_of_mem ζ hζ hϖ a Λ hx]
    have h1 : (⟨k⁻¹ * x * k, hc⟩ : inducingGroup ζ hϖ a) =
        (⟨k, hk⟩ : inducingGroup ζ hϖ a)⁻¹ * ⟨x, hx⟩ * ⟨k, hk⟩ := rfl
    rw [h1, mk_conj ζ hϖ ha, map_mul, map_mul, map_inv]
    congr 1
    rw [mul_comm (Λ ⟨k, hk⟩)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  · have hc : k⁻¹ * x * k ∉ inducingGroup ζ hϖ a := by
      intro h
      apply hx
      have : x = k * (k⁻¹ * x * k) * k⁻¹ := by group
      rw [this]
      exact (inducingGroup ζ hϖ a).mul_mem ((inducingGroup ζ hϖ a).mul_mem hk h)
        ((inducingGroup ζ hϖ a).inv_mem hk)
    rw [testFun_of_not_mem ζ hζ hϖ a Λ hc, testFun_of_not_mem ζ hζ hϖ a Λ hx]

/-- Transformation under scalars. -/
theorem testFun_scalar_mul (Λ : inducingGroup ζ hϖ a →* ℂˣ) (z : Kˣ) (g : GeneralLinear N K) :
    testFun ζ hζ hϖ a Λ (Matrix.GeneralLinearGroup.scalar (Fin N) z * g) =
      ((Λ ⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ : ℂˣ) : ℂ) * testFun ζ hζ hϖ a Λ g := by
  by_cases hg : g ∈ inducingGroup ζ hϖ a
  · have hc : Matrix.GeneralLinearGroup.scalar (Fin N) z * g ∈ inducingGroup ζ hϖ a :=
      (inducingGroup ζ hϖ a).mul_mem (scalar_mem_inducingGroup ζ hϖ a z) hg
    rw [testFun_of_mem ζ hζ hϖ a Λ hc, testFun_of_mem ζ hζ hϖ a Λ hg]
    have h1 : (⟨Matrix.GeneralLinearGroup.scalar (Fin N) z * g, hc⟩ : inducingGroup ζ hϖ a) =
        ⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ * ⟨g, hg⟩ := rfl
    have h2 : (QuotientGroup.mk (⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ * ⟨g, hg⟩ :
        inducingGroup ζ hϖ a) : inducingGroup ζ hϖ a ⧸ levelSub ζ hϖ a) =
        QuotientGroup.mk (⟨g, hg⟩ : inducingGroup ζ hϖ a) := by
      rw [QuotientGroup.eq]
      have : (⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ * ⟨g, hg⟩ : inducingGroup ζ hϖ a)⁻¹ *
          ⟨g, hg⟩ = (⟨_, scalar_mem_inducingGroup ζ hϖ a z⁻¹⟩ : inducingGroup ζ hϖ a) := by
        apply Subtype.ext
        change (Matrix.GeneralLinearGroup.scalar (Fin N) z * g)⁻¹ * g =
          Matrix.GeneralLinearGroup.scalar (Fin N) z⁻¹
        rw [mul_inv_rev, mul_assoc, ← map_inv, Matrix.GeneralLinearGroup.scalar_commute z⁻¹ g,
          ← mul_assoc, inv_mul_cancel, one_mul]
      rw [this]
      exact scalar_mem_levelSub ζ hϖ a z⁻¹
    rw [h1, h2, map_mul, Units.val_mul, mul_assoc]
  · have hc : Matrix.GeneralLinearGroup.scalar (Fin N) z * g ∉ inducingGroup ζ hϖ a := by
      intro h
      apply hg
      have : g = (Matrix.GeneralLinearGroup.scalar (Fin N) z)⁻¹ *
          (Matrix.GeneralLinearGroup.scalar (Fin N) z * g) := by group
      rw [this]
      exact (inducingGroup ζ hϖ a).mul_mem
        ((inducingGroup ζ hϖ a).inv_mem (scalar_mem_inducingGroup ζ hϖ a z)) h
    rw [testFun_of_not_mem ζ hζ hϖ a Λ hc, testFun_of_not_mem ζ hζ hϖ a Λ hg, mul_zero]

end Conj

section Analysis

/-- An open subgroup under which the test is right invariant. -/
def testInvariance (Λ : inducingGroup ζ hϖ a →* ℂˣ) : Subgroup (GeneralLinear N K) :=
  (Λ.ker ⊓ levelSub ζ hϖ a).map (inducingGroup ζ hϖ a).subtype

theorem isOpen_testInvariance (Λ : inducingGroup ζ hϖ a →* ℂˣ)
    (hΛ : IsOpen ((Λ.ker : Subgroup (inducingGroup ζ hϖ a)) : Set (inducingGroup ζ hϖ a))) :
    IsOpen (testInvariance ζ hϖ a Λ : Set (GeneralLinear N K)) := by
  have hMo : IsOpen ((levelSub ζ hϖ a : Subgroup (inducingGroup ζ hϖ a)) :
      Set (inducingGroup ζ hϖ a)) :=
    Subgroup.subgroupOf_isOpen _ _ (Subgroup.isOpen_mono (le_scalarMul _)
      (principalCongruence (n := Fin N) hϖ a).isOpen)
  exact (isOpen_inducingGroup ζ hϖ a).isOpenMap_subtype_val _ (hΛ.inter hMo)

theorem testFun_mul_right (Λ : inducingGroup ζ hϖ a →* ℂˣ) (x : GeneralLinear N K)
    {w : GeneralLinear N K} (hw : w ∈ testInvariance ζ hϖ a Λ) :
    testFun ζ hζ hϖ a Λ (x * w) = testFun ζ hζ hϖ a Λ x := by
  obtain ⟨w', ⟨hw'Λ, hw'M⟩, rfl⟩ := Subgroup.mem_map.1 hw
  change testFun ζ hζ hϖ a Λ (x * (w' : GeneralLinear N K)) = _
  by_cases hx : x ∈ inducingGroup ζ hϖ a
  · have hc : x * w' ∈ inducingGroup ζ hϖ a := (inducingGroup ζ hϖ a).mul_mem hx w'.2
    rw [testFun_of_mem ζ hζ hϖ a Λ hc, testFun_of_mem ζ hζ hϖ a Λ hx]
    have h1 : (⟨x * w', hc⟩ : inducingGroup ζ hϖ a) = ⟨x, hx⟩ * w' := rfl
    have h2 : (QuotientGroup.mk (⟨x, hx⟩ * w' : inducingGroup ζ hϖ a) :
        inducingGroup ζ hϖ a ⧸ levelSub ζ hϖ a) =
        QuotientGroup.mk (⟨x, hx⟩ : inducingGroup ζ hϖ a) := by
      rw [QuotientGroup.eq]
      have : (⟨x, hx⟩ * w' : inducingGroup ζ hϖ a)⁻¹ * ⟨x, hx⟩ = w'⁻¹ := by group
      rw [this]
      exact Subgroup.inv_mem _ hw'M
    rw [h1, h2, map_mul, MonoidHom.mem_ker.1 hw'Λ, mul_one]
  · have hc : x * w' ∉ inducingGroup ζ hϖ a := by
      intro h
      apply hx
      have : x = x * w' * (w' : GeneralLinear N K)⁻¹ := by group
      rw [this]
      exact (inducingGroup ζ hϖ a).mul_mem h ((inducingGroup ζ hϖ a).inv_mem w'.2)
    rw [testFun_of_not_mem ζ hζ hϖ a Λ hc, testFun_of_not_mem ζ hζ hϖ a Λ hx]

/-- **Local constancy.** -/
theorem isLocallyConstant_testFun (Λ : inducingGroup ζ hϖ a →* ℂˣ)
    (hΛ : IsOpen ((Λ.ker : Subgroup (inducingGroup ζ hϖ a)) : Set (inducingGroup ζ hϖ a))) :
    IsLocallyConstant (testFun ζ hζ hϖ a Λ) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨x • (testInvariance ζ hϖ a Λ : Set (GeneralLinear N K)),
    (isOpen_testInvariance ζ hϖ a Λ hΛ).leftCoset x, ⟨1, Subgroup.one_mem _, mul_one x⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact testFun_mul_right ζ hζ hϖ a Λ x hw

theorem support_testFun (Λ : inducingGroup ζ hϖ a →* ℂˣ) :
    Function.support (testFun ζ hζ hϖ a Λ) = testSet ζ hζ hϖ a := by
  ext g
  exact testFun_ne_zero_iff ζ hζ hϖ a Λ g

/-- **Compact support modulo the centre.** -/
theorem isCompact_quotientSupport_testFun (Λ : inducingGroup ζ hϖ a →* ℂˣ) :
    IsCompact (Hecke.CentralCharacterTest.quotientSupport
      (GeneralLinear.scalar : Kˣ →* GeneralLinear N K).range (testFun ζ hζ hϖ a Λ)) := by
  have heq : Hecke.CentralCharacterTest.quotientSupport
      (GeneralLinear.scalar : Kˣ →* GeneralLinear N K).range (testFun ζ hζ hϖ a Λ) =
      (fun k : GeneralLinear N K =>
        (QuotientGroup.mk (zetaGL ζ hζ * k) :
          GeneralLinear N K ⧸ (GeneralLinear.scalar : Kˣ →* GeneralLinear N K).range)) ''
        (principalCongruence (n := Fin N) hϖ a : Set (GeneralLinear N K)) := by
    rw [Hecke.CentralCharacterTest.quotientSupport, support_testFun]
    ext q
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨z, k, hk, rfl⟩ := (mem_testSet_iff ζ hζ hϖ a g).1 hg
      refine ⟨k, hk, ?_⟩
      change QuotientGroup.mk (zetaGL ζ hζ * k) = QuotientGroup.mk _
      rw [QuotientGroup.eq]
      refine ⟨z, ?_⟩
      change Matrix.GeneralLinearGroup.scalar (Fin N) z = (zetaGL ζ hζ * k)⁻¹ *
        (zetaGL ζ hζ * (Matrix.GeneralLinearGroup.scalar (Fin N) z * k))
      rw [Matrix.GeneralLinearGroup.scalar_commute z k]
      group
    · rintro ⟨k, hk, rfl⟩
      refine ⟨zetaGL ζ hζ * k, (mem_testSet_iff ζ hζ hϖ a _).2 ⟨1, k, hk, by simp⟩, rfl⟩
  rw [heq]
  exact (isCompact_principalCongruence hϖ a).image
    (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id))

/-- **Regular ellipticity of the support.** -/
theorem isRegularElliptic_of_mem_testSet [CharZero K] (ha : 1 ≤ a)
    (hirr : Irreducible (ζ.map (IsLocalRing.residue 𝒪[K])).charpoly) {g : GeneralLinear N K}
    (hg : g ∈ testSet ζ hζ hϖ a) : JacquetLanglands.IsRegularElliptic g := by
  obtain ⟨z, k₀, B, hgz, hB⟩ := exists_eq_smul_of_mem_testSet ζ hζ hϖ a hg
  refine isRegularElliptic_of_residue (Units.ne_zero z) hgz ?_
  have hr : IsLocalRing.residue 𝒪[K] ϖ = 0 :=
    ((residueData_of_irreducible hϖ).map_eq_zero_iff ϖ).2 dvd_rfl
  have hk : (k₀ : Matrix (Fin N) (Fin N) 𝒪[K]).map (IsLocalRing.residue 𝒪[K]) = 1 := by
    have h1 : (k₀ : Matrix (Fin N) (Fin N) 𝒪[K]) = 1 + ϖ ^ a • B := by rw [← hB]; abel
    rw [h1, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    have : (ϖ ^ a • B).map (IsLocalRing.residue 𝒪[K]) = 0 := by
      ext i j
      simp [hr, zero_pow (by omega : a ≠ 0)]
    rw [this, add_zero]
  rw [Matrix.map_mul, hk, mul_one]
  exact hirr

/-- **Supercuspidal expansion** of the test. -/
theorem testFun_mem_span (hN : 0 < N) {e M : ℕ}
    (hζr : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[K])) e M) (ha : 1 ≤ a)
    (ψ : AddChar K Circle) (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1)
    (hψO : ∃ c : 𝒪[K], ψ c ≠ 1) (l : Kˣ →* Circle) (Λ : inducingGroup ζ hϖ a →* ℂˣ)
    (hΛopen : IsOpen ((Λ.ker : Subgroup (inducingGroup ζ hϖ a)) : Set (inducingGroup ζ hϖ a)))
    (hΛ : ∀ k (hk : k ∈ principalCongruence (n := Fin N) hϖ a),
      ((Λ ⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : ℂˣ) : ℂ) =
        (betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ : ℂ) *
          (l (Matrix.GeneralLinearGroup.det k) : ℂ)) :
    testFun ζ hζ hϖ a Λ ∈ Submodule.span ℂ {F | IsSupercuspidalCoefficient F} := by
  unfold testFun
  exact mem_span_isSupercuspidalCoefficient hN hζr hϖ ha ψ hψ hψO l Λ hΛopen hΛ
    (levelSub ζ hϖ a) (principalCongruence_mem_levelSub ζ hϖ a)
    (fun z _ => scalar_mem_levelSub ζ hϖ a z)
    (fun q => if q = QuotientGroup.mk (⟨zetaGL ζ hζ, zetaGL_mem ζ hζ hϖ a⟩ :
      inducingGroup ζ hϖ a) then (1 : ℂ) else 0)

end Analysis

end Test

end Langlands.BaseChange.ResidueRigidity
