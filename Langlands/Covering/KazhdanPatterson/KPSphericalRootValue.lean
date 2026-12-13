import Langlands.Covering.KazhdanPatterson.KPSphericalRecursionCriterion
import Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner

/-! # Pointwise transformations of the rank-one spherical integrand -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.PositiveSpherical GeneralLinear.IntegralReduction
  GeneralLinear.Iwasawa Conductor Multiplicative

variable {F : Type*} [Field F] [ValuativeRel F] {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  {i j : Fin (m+1)} (h : i.val + 1 = j.val)
  (ω : Multiplicative (Fin (m+1) → ℤ) →* ℂˣ) (hω : ω (ofAdd 1) = M.χ M.tC)

local notation "v" => ValuativeRel.valuation F
local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m
local notation "s" => simpleReflection i j
local notation "S" => integralPerm v (simpleReflection i j)

/-- The upper root element in the indicated adjacent position. -/
def simpleUpper (x : F) : upperUnipotent (m+1) F :=
  ⟨PositiveSpherical.transvectionUnit i j (ne_of_succ h) x,
    transvectionUnit_mem_upperUnipotent (lt_of_succ h) x⟩

/-- The integrand at the simple reflection, evaluated on the spherical vector. -/
def rootValueAt (g : E) (x : F) : ℂ :=
  M.sphericalVector ω ((M.κ S)⁻¹ * M.nU (simpleUpper h x) * g)

lemma inv_conj_nU_eq (d : E) (u u' : upperUnipotent (m+1) F)
    (he : (M.proj d)⁻¹ * u.val * M.proj d = u'.val) :
    d⁻¹ * M.nU u * d = M.nU u' := by
  have he' : M.proj d⁻¹ * u.val * (M.proj d⁻¹)⁻¹ = u'.val := by rwa [map_inv, inv_inv]
  have hm := he'.symm ▸ u'.property
  have hc := M.conj_nU d⁻¹ u hm
  rw [inv_inv] at hc
  exact hc.trans (congrArg M.nU (Subtype.ext he'))

lemma simpleUpper_conj_diag (a : E) {d : Fin (m+1) → Fˣ} (hd : M.proj a = diagonalUnits d) (x : F) :
    a⁻¹ * M.nU (simpleUpper h x) * a = M.nU (simpleUpper h ((d i : F)⁻¹ * (d j : F) * x)) := by
  apply M.inv_conj_nU_eq
  rw [hd]
  exact diagonalUnits_inv_conj_transvectionUnit h d x

include hω in
lemma rootValueAt_nU (g : E) (u : upperUnipotent (m+1) F) (x : F) :
    M.rootValueAt h ω (M.nU u * g) x = M.rootValueAt h ω g (u.val i j + x) := by
  let a := simpleUpper h x * u * (simpleUpper h (u.val i j + x))⁻¹
  have hm : (M.proj (M.κ S))⁻¹ * a.val * M.proj (M.κ S) ∈ upperUnipotent (m+1) F := by
    rw [M.proj_κ]
    exact permutation_inv_conj_mem_upperUnipotent_of_entry h a.property
      (transvection_conj_entry h u.property x)
  let a' : upperUnipotent (m+1) F := ⟨_, hm⟩
  unfold rootValueAt
  rw [← (M.isSemiSpherical_sphericalVector ω hω).nU_mul a'
    ((M.κ S)⁻¹ * M.nU (simpleUpper h (u.val i j + x)) * g),
    ← M.inv_conj_nU_eq (M.κ S) a a' rfl]
  simp only [a, map_mul, map_inv]
  congr 1
  group

include hω in
lemma rootValueAt_κ (g : E) (k : K) (x : F) :
    M.rootValueAt h ω (g * M.κ k) x = M.rootValueAt h ω g x := by
  rw [rootValueAt, ← mul_assoc, (M.isSemiSpherical_sphericalVector ω hω).mul_κ, rootValueAt]

include hω in
lemma rootValueAt_ζ (g : E) (c : C) (x : F) :
    M.rootValueAt h ω (M.ζ c * g) x = (M.χ c : ℂ) * M.rootValueAt h ω g x := by
  rw [rootValueAt, ← mul_assoc, ← M.ζ_comm, mul_assoc,
    (M.isSemiSpherical_sphericalVector ω hω).ζ_mul, rootValueAt]

include hω in
lemma rootValueAt_diag (g : E) (d : Fin (m+1) → Fˣ) (hd : diagonalUnits d ∈ K) (x : F) :
    M.rootValueAt h ω (M.κ ⟨_, hd⟩ * g) x = M.rootValueAt h ω g ((d i : F)⁻¹ * (d j : F) * x) := by
  let k : K := ⟨_, hd⟩
  have he : (S⁻¹ * k * S).val = diagonalUnits (d ∘ s) := permutation_inv_conj_diagonalUnits s d
  have hm : diagonalUnits (d ∘ s) ∈ K := he ▸ (S⁻¹ * k * S).property
  have hk : (⟨_, hm⟩ : K) = S⁻¹ * k * S := Subtype.ext he.symm
  unfold rootValueAt
  rw [← (M.isSemiSpherical_sphericalVector ω hω).diag_mul _ hm
      ((M.κ S)⁻¹ * M.nU (simpleUpper h ((d i : F)⁻¹ * (d j : F) * x)) * g),
    hk, map_mul, map_mul, map_inv, ← M.simpleUpper_conj_diag h (M.κ k) (M.proj_κ k) x]
  change M.sphericalVector ω (_ * (M.κ k * g)) = _
  congr 1
  group

include hω in
lemma rootValueAt_t (g : E) (a : Multiplicative (Fin (m+1) → ℤ)) (x : F) :
    M.rootValueAt h ω (M.t a * g) x = (ω (latticeSwap i j a) : ℂ) *
      M.rootValueAt h ω g (((M.ϖ ^ ((M.n : ℤ) * (toAdd a j - toAdd a i)) : Fˣ) : F) * x) := by
  have he : (M.t a)⁻¹ * M.nU (simpleUpper h x) * M.t a =
      M.nU (simpleUpper h (((M.ϖ ^ ((M.n : ℤ) * (toAdd a j - toAdd a i)) : Fˣ) : F) * x)) := by
    apply M.inv_conj_nU_eq
    rw [M.proj_t]
    rw [show (M.n : ℤ) * (toAdd a j - toAdd a i) = (M.n • toAdd a) j - (M.n • toAdd a) i by
      simp only [Pi.smul_apply, nsmul_eq_mul, mul_sub]]
    exact torus_conj_transvection (π := M.ϖ) h (M.n • toAdd a) x
  have hs : (M.κ S)⁻¹ * M.t a * M.κ S = M.t (latticeSwap i j a) := M.perm_conj_t s (S).property a
  unfold rootValueAt
  rw [← M.sphericalVector_t_mul ω hω, ← hs, ← he]
  congr 1
  group

end Langlands.KazhdanPatterson.CoverSphericalModel
