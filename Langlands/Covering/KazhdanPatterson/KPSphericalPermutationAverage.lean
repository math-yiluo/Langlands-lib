import Langlands.Group.GL.IntegralOppositeBruhat
import Langlands.Covering.KazhdanPatterson.KPSphericalCartanAverage
import Langlands.Covering.KazhdanPatterson.SphericalFiniteAverage

/-! # Reduction of the spherical average comparison to permutations -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.IntegralReduction
  GeneralLinear.TorusConjugateIntegral Conductor Multiplicative

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C E' C' : Type*} [Group E] [Group C] [Group E'] [Group C']
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  (N : CoverSphericalModel (ValuativeRel.valuation F) m E' C')
  (b : SphericalDominantExponents m)

local notation "v" => ValuativeRel.valuation F
local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "K" => integralSubgroup O m
local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ
local notation "P" => MonoidHom.ker (reduction O m)

variable (ω : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ) (hω : ω (ofAdd 1) = M.χ M.tC)

/-- The normalized spherical function on the integral group at a fixed Cartan parameter. -/
def cartanValue (k : K) : ℂ :=
  M.sphericalVector ω (M.κ k * M.t (ofAdd b.val)) / M.cartanFactor b

include hω in
lemma cartanValue_eq {k l : K} (h : k⁻¹ * l ∈ M.cartanStabilizer b) :
    M.cartanValue b ω k = M.cartanValue b ω l := by
  unfold cartanValue
  rw [M.sphericalVector_cartan_eq_of_mk_eq b ω hω (QuotientGroup.eq.mpr h)]

include hω in
lemma cartanValue_upper (u : K) (hu : u.val ∈ upperUnipotent (m+1) F) (k : K) :
    M.cartanValue b ω (u * k) = M.cartanValue b ω k := by
  unfold cartanValue
  rw [map_mul, ← M.nU_eq_κ ⟨_, hu⟩ u rfl, mul_assoc,
    (M.isSemiSpherical_sphericalVector ω hω).nU_mul]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma lower_mem_cartanStabilizer (l : K) (hl : ∀ i j, i < j → l.val i j = 0) :
    l ∈ M.cartanStabilizer b := by
  change l.val ∈ conjIntegral v M.ϖ (M.n • b.val)
  rw [mem_conjIntegral_iff_le _ _ l.property]
  intro i j
  rcases lt_or_ge i j with hij | hij
  · rw [hl i j hij, map_zero]; exact zero_le
  · have h := (Valuation.mem_integer_iff v _).mp (((mem_integralSubgroup _ _ _).mp l.property).1 i j)
    have he : (M.n • b.val) i - (M.n • b.val) j ≤ 0 :=
      sub_nonpos.mpr (nsmul_le_nsmul_right (b.property.1 hij) _)
    exact h.trans (by simpa using (zpow_right_strictAnti₀ (valuation_pos v M.ϖ) M.hϖ.1).antitone he)

include hω in
lemma cartanValue_lower (k l : K) (hl : ∀ i j, i < j → l.val i j = 0) :
    M.cartanValue b ω (k * l) = M.cartanValue b ω k := by
  symm
  apply M.cartanValue_eq b ω hω
  rw [inv_mul_cancel_left]
  exact M.lower_mem_cartanStabilizer b l hl

variable (U : Subgroup (integralSubgroup (ValuativeRel.valuation F).integer m)) [U.FiniteIndex] [U.Normal] (hU : U ≤ M.cartanStabilizer b)

/-- Average over the principal congruence kernel using the fixed finite level `U`. -/
def congruenceAverage (k : K) : ℂ :=
  sphericalFiniteAverage P U (M.cartanIntegrand b ω k)

include hω hU in
lemma congruenceAverage_fiber {k l : K} (h : reduction O m k = reduction O m l) :
    M.congruenceAverage b ω U k = M.congruenceAverage b ω U l :=
  sphericalFiniteAverage.fiber P U (reduction O m) rfl (M.cartanValue b ω)
    (fun _ _ h => M.cartanValue_eq b ω hω (hU h)) h

include hω hU in
lemma congruenceAverage_upper (u : K) (hu : u.val ∈ upperUnipotent (m+1) F) (k : K) :
    M.congruenceAverage b ω U (u * k) = M.congruenceAverage b ω U k :=
  sphericalFiniteAverage.left_symmetry P U (M.cartanValue b ω)
    (fun _ _ h => M.cartanValue_eq b ω hω (hU h)) u (M.cartanValue_upper b ω hω u hu) k

omit [U.Normal] in
include hω in
lemma congruenceAverage_lower (k l : K) (hl : ∀ i j, i < j → l.val i j = 0) :
    M.congruenceAverage b ω U (k * l) = M.congruenceAverage b ω U k := by
  apply sphericalFiniteAverage.congr
  intro p _
  change M.cartanValue b ω (p * (k * l)) = M.cartanValue b ω (p * k)
  rw [← mul_assoc, M.cartanValue_lower b ω hω _ _ hl]

include hω hU in
lemma congruenceAverage_perm {k u l : K} {w : Equiv.Perm (Fin (m+1))}
    (hu : u.val ∈ upperUnipotent (m+1) F) (hl : ∀ i j, i < j → l.val i j = 0)
    (hk : reduction O m k = reduction O m (u * integralPerm v w * l)) :
    M.congruenceAverage b ω U k = M.congruenceAverage b ω U (integralPerm v w) := by
  rw [M.congruenceAverage_fiber b ω hω U hU hk, M.congruenceAverage_lower b ω hω U _ l hl,
    M.congruenceAverage_upper b ω hω U hU u hu]

include hω in
/-- The eigenvalue comparison only needs the averages on permutation representatives,
with the level chosen inside both Cartan stabilizers. -/
theorem eigenvalue_eq_of_perm [TopologicalSpace E'] [IsTopologicalGroup E']
    (hM : M.n = 1) (hπ : N.ϖ = M.ϖ) (ho : FML.ord F (M.ϖ : F) = 1)
    (hc : IsCompact (N.κ.range : Set E')) (hop : IsOpen (N.κ.range : Set E'))
    (η : X) (hη : η (ofAdd 1) = N.χ N.tC)
    (he : ∀ (V : Subgroup (K)) [V.FiniteIndex] [V.Normal], V ≤ N.cartanStabilizer b →
      ∀ w : Equiv.Perm (Fin (m+1)),
        N.congruenceAverage b η V (integralPerm v w) = M.congruenceAverage b ω V (integralPerm v w)) :
    N.sphericalEigenvalue η (N.normalizedCartanFunction b) =
      M.sphericalEigenvalue ω (M.normalizedCartanFunction b) := by
  let : Finite (K ⧸ N.cartanStabilizer b) := N.finite_cartanQuotient b hc hop
  let : (N.cartanStabilizer b).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let V := (N.cartanStabilizer b).normalCore
  have hV : V ≤ N.cartanStabilizer b := Subgroup.normalCore_le _
  refine M.eigenvalue_eq_of_average N b hM hπ ho hc hop ω η hω hη
    (sphericalFiniteAverage P V) (sphericalFiniteAverage.one P V) ?_
  intro k
  obtain ⟨u, hu, w, l, hl, hk⟩ := exists_reduction_upper_perm_lower v k
  exact (N.congruenceAverage_perm b η hη V hV hu hl hk).trans ((he V hV w).trans
    (M.congruenceAverage_perm b ω hω V (hV.trans (M.cartanStabilizer_le N b hM hπ)) hu hl hk).symm)

end Langlands.KazhdanPatterson.CoverSphericalModel
