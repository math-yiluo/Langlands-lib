import Langlands.Representation.NormalizedIntertwining.TemperedLeviCoefficientBound
import Langlands.Representation.NormalizedIntertwining.UnnormalizedDecay

/-!
# Spherical majorants for the intertwining integral of tempered blocks

For tempered blocks the coefficients on the block Levi subgroup are bounded by `leviMajorant`
(`TemperedLeviCoefficientBound`). Along the representatives `w_σ⁻¹ n w_σ` of the quotient
`(U ∩ U') \ U'`, the weight `|δ_P^{1/2} χ| · leviMajorant` at the Levi component is a character of
the Iwasawa exponent, and it is bounded by a spherical function of an exponent character. This
gives local uniform decay of the weights against an integrable spherical majorant. See the paired
Markdown.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal BigOperators

namespace Langlands.NormalizedIntertwining.TemperedStrict

open GeneralLinear Geometric Aubert.General
open Langlands.GeneralLinear.PositiveSpherical Langlands.GeneralLinear.IwasawaMinor
open Langlands.Plancherel
open Langlands.NormalizedIntertwining.Unnormalized

universe uF

/-! ### The degree as a weighted sum -/

/-- `∑_{a<b} (λ_a - λ_b) = ∑_a (n - 1 - 2a) λ_a`. -/
theorem degree_eq_sum {n : ℕ} (lam : Fin n → ℤ) :
    CartanQuotient.degree lam = ∑ a : Fin n, ((n : ℤ) - 1 - 2 * ((a : ℕ) : ℤ)) * lam a := by
  unfold CartanQuotient.degree
  simp only [Finset.sum_sub_distrib]
  have hA : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), lam i =
      ∑ a : Fin n, ((n : ℤ) - 1 - ((a : ℕ) : ℤ)) * lam a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun j : Fin n => a < j).card = n - 1 - a := by
      rw [← Fin.card_Ioi]
      congr 1
      ext j
      simp
    have ha := a.isLt
    rw [hc]
    congr 1
    omega
  have hB : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), lam j =
      ∑ a : Fin n, ((a : ℕ) : ℤ) * lam a := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.filter fun i => i < j)
      (fun x y => by simp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun i : Fin n => i < a).card = a := by
      rw [← Fin.card_Iio]
      congr 1
      ext j
      simp
    rw [hc]
  rw [hA, hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem residueCardinality_pos {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (0 : ℝ) < LocalField.residueCardinality F := by
  have h := LocalField.residueCardinality_gt_one F
  exact_mod_cast zero_lt_one.trans h

/-- `Q ^ (x ∑_{a<b} (λ_a - λ_b)) = ∏_a (Q ^ (x (n - 1 - 2a))) ^ λ_a`. -/
theorem rpow_degree_eq_prod {n : ℕ} {Q : ℝ} (hQ : 0 < Q) (x : ℝ) (lam : Fin n → ℤ) :
    Q ^ (x * (CartanQuotient.degree lam : ℝ)) =
      ∏ a : Fin n, (Q ^ (x * ((((n : ℤ) - 1 - 2 * ((a : ℕ) : ℤ)) : ℤ) : ℝ))) ^ lam a := by
  rw [degree_eq_sum, Int.cast_sum, Finset.mul_sum, Real.rpow_sum_of_pos hQ]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Real.rpow_intCast, ← Real.rpow_mul hQ.le, Int.cast_mul, mul_assoc]

/-! ### Increments and the comparison character -/

section Increments

variable {m : ℕ}

theorem shifted_mul {G : Type*} [CommGroup G] (w w' : Fin (m + 1) → G) (n : ℕ) :
    shifted (w * w') n = shifted w n * shifted w' n := by
  cases n with
  | zero => simp [shifted]
  | succ n =>
    simp only [shifted]
    split_ifs <;> simp

theorem increment_mul {G : Type*} [CommGroup G] (w w' : Fin (m + 1) → G) (k : Fin (m + 1)) :
    increment (w * w') k = increment w k * increment w' k := by
  simp only [increment, shifted_mul, mul_div_mul_comm]

/-- If all tail sums of `λ` are nonpositive and `(w_k / w_{k-1})⁻¹ ≤ β_k` for all `k`, then
`∏_a w_a ^ λ_a` is at most the comparison character `∏_k β_k ^ (-S_k(λ))` at `λ`. -/
theorem prod_zpow_le_sphericalChar (w β : Fin (m + 1) → ℝ≥0ˣ) (lam : Fin (m + 1) → ℤ)
    (hS : ∀ i, tailSum lam i ≤ 0)
    (hβ : ∀ i, (((increment w i)⁻¹ : ℝ≥0ˣ) : ℝ≥0) ≤ (β i : ℝ≥0)) :
    (((∏ a, w a ^ lam a : ℝ≥0ˣ) : ℝ≥0) : ℝ) ≤
      (((sphericalChar β (Multiplicative.ofAdd lam) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [prod_zpow_eq_prod_increment_zpow_tailSum, sphericalChar_apply, NNReal.coe_le_coe,
    Units.coe_prod, Units.coe_prod]
  refine Finset.prod_le_prod fun i _ => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, -tailSum lam i = n := ⟨(-tailSum lam i).toNat, by
    have := hS i
    omega⟩
  have hinc : increment w i ^ tailSum lam i = (increment w i)⁻¹ ^ (-tailSum lam i) := by
    rw [_root_.inv_zpow', neg_neg]
  rw [hinc, hn, _root_.zpow_natCast, _root_.zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
  exact pow_le_pow_left₀ (by positivity) (hβ i) n

end Increments

/-! ### Block majorants of Iwasawa factors -/

section Blocks

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance temperedDecayFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance temperedDecayFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance temperedDecayFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance temperedDecayFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance temperedDecayFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance temperedDecayFieldSecondCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance temperedDecayGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance temperedDecayGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {ϖ : F.Carrierˣ} (hϖ : FML.ord F.Carrier (ϖ : F.Carrier) = 1) (ε : ℝ)

/-- The block majorant of `u ϖ^λ c` (`u` upper unipotent, `c` integral) depends only on `λ`. -/
theorem blockMajorant_eq {n : ℕ} {x u c : GeneralLinear n F.Carrier} {lam : Fin n → ℤ}
    (hu : u ∈ upperUnipotent n F.Carrier) (hc : c ∈ compactOpen F n)
    (hx : x = u * Iwasawa.torus ϖ lam * c) :
    blockMajorant F hϖ ε n x = (LocalField.residueCardinality F.Carrier : ℝ) ^
      (-(1 / 2 - ε) * (CartanQuotient.degree lam : ℝ)) := by
  cases n with
  | zero => simp [blockMajorant, CartanQuotient.degree]
  | succ n =>
    rw [hx, blockMajorant, iwasawaExponent_mul_integral hϖ _
      (mem_maximalCompact_of_mem_compactOpen F hc), iwasawaExponent_unipotent_mul hϖ _ hu,
      iwasawaExponent_torus]

variable {m : ℕ} (B : BlockShape (m + 1))

/-- The entries of a diagonal block of a Levi element. -/
theorem leviEquiv_symm_apply_apply (x : B.leviSubgroup F.Carrier) (i : Fin B.length)
    (a b : Fin (B.size i)) :
    (((B.leviEquiv F.Carrier).symm x i : GeneralLinear (B.size i) F.Carrier) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F.Carrier) a b =
      ((x : GeneralLinear (m + 1) F.Carrier) : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier)
        (B.index i a) (B.index i b) :=
  rfl

/-- The diagonal blocks of the Levi projection of an upper unipotent element are upper
unipotent. -/
theorem block_projection_mem_upperUnipotent (q : B.parabolic F.Carrier)
    (hq : (q : GeneralLinear (m + 1) F.Carrier) ∈ upperUnipotent (m + 1) F.Carrier)
    (i : Fin B.length) :
    (B.leviEquiv F.Carrier).symm (B.generalSemidirectDecomposition.projection q) i ∈
      upperUnipotent (B.size i) F.Carrier := by
  constructor
  · intro a b hab
    rw [leviEquiv_symm_apply_apply, projection_apply_index]
    exact hq.1 ((index_strictMono B i) hab)
  · intro a
    rw [leviEquiv_symm_apply_apply, projection_apply_index]
    exact hq.2 _

/-- The diagonal blocks of the Levi projection of an integral element are integral. -/
theorem block_projection_mem_compactOpen (q : B.parabolic F.Carrier)
    (hq : (q : GeneralLinear (m + 1) F.Carrier) ∈ compactOpen F (m + 1)) (i : Fin B.length) :
    (B.leviEquiv F.Carrier).symm (B.generalSemidirectDecomposition.projection q) i ∈
      compactOpen F (B.size i) := by
  have hq' := (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hq
  have hqi : ((q⁻¹ : B.parabolic F.Carrier) : GeneralLinear (m + 1) F.Carrier) ∈
      compactOpen F (m + 1) := by
    rw [Subgroup.coe_inv]
    exact inv_mem hq
  have hqi' := (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hqi
  have hinv : ((B.leviEquiv F.Carrier).symm (B.generalSemidirectDecomposition.projection q) i)⁻¹ =
      (B.leviEquiv F.Carrier).symm (B.generalSemidirectDecomposition.projection q⁻¹) i := by
    rw [map_inv, map_inv]
    rfl
  refine (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [leviEquiv_symm_apply_apply, projection_apply_index]
    exact hq'.1 _ _
  · rw [hinv, leviEquiv_symm_apply_apply, projection_apply_index]
    exact hqi'.1 _ _

/-- The diagonal blocks of a diagonal matrix. -/
theorem block_torusLevi (d : Fin (m + 1) → F.Carrierˣ) (i : Fin B.length) :
    (B.leviEquiv F.Carrier).symm (torusLevi F B d) i =
      Iwasawa.diagonalUnits fun a => d (B.index i a) := by
  apply Units.ext
  ext a b
  rw [leviEquiv_symm_apply_apply, torusLevi_val, Iwasawa.diagonalUnits_val,
    Iwasawa.diagonalUnits_val]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ ((B.index i).injective.ne hab)]

/-- **The Levi majorant at the Levi component.** If `q κ = u ϖ^λ k` with `κ, k` integral and `u`
upper unipotent, the Levi majorant of the Levi projection of `q` is
`∏_i q_F ^ (-(1/2 - ε) ∑_{a<b} (λ_{i,a} - λ_{i,b}))`, with `λ_{i,·}` the restriction of `λ` to
block `i`. -/
theorem leviMajorant_projection_eq {q : B.parabolic F.Carrier}
    {κ u k : GeneralLinear (m + 1) F.Carrier}
    (hκ : κ ∈ compactOpen F (m + 1)) (hu : u ∈ upperUnipotent (m + 1) F.Carrier)
    (hk : k ∈ compactOpen F (m + 1)) {lam : Fin (m + 1) → ℤ}
    (hfac : (q : GeneralLinear (m + 1) F.Carrier) * κ = u * Iwasawa.torus ϖ lam * k) :
    leviMajorant F hϖ ε B (B.generalSemidirectDecomposition.projection q) =
      ∏ i, (LocalField.residueCardinality F.Carrier : ℝ) ^
        (-(1 / 2 - ε) * (CartanQuotient.degree (fun a => lam (B.index i a)) : ℝ)) := by
  have huP : u ∈ B.parabolic F.Carrier :=
    B.mem_parabolic_of_isUpperTriangular u fun i j h => hu.1 h
  let tP : B.parabolic F.Carrier :=
    ⟨(torusLevi F B fun a => ϖ ^ lam a : B.leviSubgroup F.Carrier),
      B.generalSemidirectDecomposition.levi_le (torusLevi F B fun a => ϖ ^ lam a).2⟩
  let uP : B.parabolic F.Carrier := ⟨u, huP⟩
  let cP : B.parabolic F.Carrier := (uP * tP)⁻¹ * q
  have hc : ((cP : B.parabolic F.Carrier) : GeneralLinear (m + 1) F.Carrier) = k * κ⁻¹ := by
    change (u * Iwasawa.torus ϖ lam)⁻¹ * (q : GeneralLinear (m + 1) F.Carrier) = k * κ⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hfac, mul_inv_cancel_right]
  have hcK : ((cP : B.parabolic F.Carrier) : GeneralLinear (m + 1) F.Carrier) ∈
      compactOpen F (m + 1) := by
    rw [hc]
    exact mul_mem hk (inv_mem hκ)
  have hq : q = uP * tP * cP := by
    simp only [cP, mul_inv_cancel_left]
  have htP : B.generalSemidirectDecomposition.projection tP = torusLevi F B fun a => ϖ ^ lam a :=
    B.generalSemidirectDecomposition.projection_levi (torusLevi F B fun a => ϖ ^ lam a)
  unfold leviMajorant
  refine Finset.prod_congr rfl fun i _ => ?_
  refine blockMajorant_eq F hϖ ε (block_projection_mem_upperUnipotent F B uP hu i)
    (block_projection_mem_compactOpen F B cP hcK i) ?_
  rw [hq, map_mul, map_mul, map_mul, map_mul, htP, Pi.mul_apply, Pi.mul_apply, block_torusLevi]
  rfl

/-! ### The tempered weight as a character of the Iwasawa exponent -/

/-- `c_a = n_i - 1 - 2j` for the coordinate `a` in position `j` of block `i`, of size `n_i`. -/
def blockExponent (a : Fin (m + 1)) : ℤ :=
  (B.size (B.indexEquiv.symm a).1 : ℤ) - 1 - 2 * (((B.indexEquiv.symm a).2 : ℕ) : ℤ)

theorem blockExponent_index (i : Fin B.length) (j : Fin (B.size i)) :
    blockExponent B (B.index i j) = (B.size i : ℤ) - 1 - 2 * ((j : ℕ) : ℤ) := by
  have h : B.indexEquiv.symm (B.index i j) = ⟨i, j⟩ := B.indexEquiv.symm_apply_apply _
  rw [blockExponent, h]

/-- The unit `q ^ (-(1/2 - ε) c_a)`, with `q` the residue field cardinality. -/
def blockWeight (a : Fin (m + 1)) : ℝ≥0ˣ :=
  Units.mk0 ⟨(LocalField.residueCardinality F.Carrier : ℝ) ^
      (-(1 / 2 - ε) * (blockExponent B a : ℝ)), Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
    (by
      intro h
      have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
      simp only [NNReal.coe_zero] at h'
      exact (Real.rpow_pos_of_pos residueCardinality_pos _).ne' h')

theorem blockWeight_val (a : Fin (m + 1)) :
    (((blockWeight F ε B a : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      (LocalField.residueCardinality F.Carrier : ℝ) ^ (-(1 / 2 - ε) * (blockExponent B a : ℝ)) :=
  rfl

/-- The product of the block terms of `leviMajorant` is a character of `λ`. -/
theorem prod_rpow_degree_eq (lam : Fin (m + 1) → ℤ) :
    ∏ i, (LocalField.residueCardinality F.Carrier : ℝ) ^
        (-(1 / 2 - ε) * (CartanQuotient.degree (fun a => lam (B.index i a)) : ℝ)) =
      (((∏ a, blockWeight F ε B a ^ lam a : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [Units.coe_prod, NNReal.coe_prod, ← Equiv.prod_comp B.indexEquiv, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rpow_degree_eq_prod residueCardinality_pos]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, blockWeight_val,
    show B.indexEquiv ⟨i, j⟩ = B.index i j from rfl, blockExponent_index]

/-- `|δ_P^{1/2} χ|(ϖ_a) · q ^ (-(1/2 - ε) c_a)`. -/
def temperedUnif (χ : unramifiedCharacters (leviNorms F B)) (a : Fin (m + 1)) : ℝ≥0ˣ :=
  omegaUnif F B χ a * blockWeight F ε B a

variable (σ : Equiv.Perm (Fin B.length))

/-- **The tempered weight bound.** For a representative `n̄ = w_σ⁻¹ n w_σ = q κ` with `q` in the
parabolic and `κ` integral, `|δ_P^{1/2} χ| · leviMajorant` at the Levi projection of `q` is at
most the spherical function of the comparison character `λ ↦ ∏_k β_k ^ (-S_k(λ))` at `n̄` if
`β_k ≥ (ψ_k / ψ_{k-1})⁻¹` for every `k`, where `ψ = temperedUnif χ` and `ψ_{-1} = 1`. -/
theorem temperedWeight_le_spherical (χ : unramifiedCharacters (leviNorms F B))
    (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) (q : B.parabolic F.Carrier)
    (κ : compactOpen F (m + 1))
    (hfac : ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier) =
      (q : GeneralLinear (m + 1) F.Carrier) * (κ : GeneralLinear (m + 1) F.Carrier))
    (β : Fin (m + 1) → ℝ≥0ˣ)
    (hβ : ∀ i, (((increment (temperedUnif F ε B χ) i)⁻¹ : ℝ≥0ˣ) : ℝ≥0) ≤ (β i : ℝ≥0)) :
    ‖((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        B.generalSemidirectDecomposition.levi_le_normalizer
        (B.generalSemidirectDecomposition.projection q) : ℂˣ) : ℂ)‖ *
      (‖((χ.val (B.generalSemidirectDecomposition.projection q) : ℂˣ) : ℂ)‖ *
        leviMajorant F (ord_uniformizerUnit F) ε B
          (B.generalSemidirectDecomposition.projection q)) ≤
      (spherical (ord_uniformizerUnit F) (sphericalChar β)
        ((inversionSection F B σ n : targetRadical F B σ) :
          GeneralLinear (m + 1) F.Carrier)).toReal := by
  set nbar : GeneralLinear (m + 1) F.Carrier :=
    ((inversionSection F B σ n : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier)
    with hnbar
  let hϖ' := isUniformizingElement_of_ord_eq_one (ord_uniformizerUnit F)
  obtain ⟨u, hu, k, hk, hn⟩ := Iwasawa.exists_eq_exponent hϖ' nbar
  have hkK : k ∈ compactOpen F (m + 1) := mem_compactOpen_of_mem_maximalCompact F hk
  have hlow : ∀ a b : Fin (m + 1), a < b →
      (nbar : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) a b = 0 :=
    fun a b h => inversionSection_apply_of_lt F B σ n h
  have hdiag : ∀ a, (nbar : Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier) a a = 1 :=
    inversionSection_apply_self F B σ n
  set lam := Iwasawa.exponent hϖ' nbar with hlam
  have hfac' : (q : GeneralLinear (m + 1) F.Carrier) * (κ : GeneralLinear (m + 1) F.Carrier) =
      u * Iwasawa.torus (uniformizerUnit F) lam * k := by
    rw [← hfac]
    exact hn
  have hω := omegaLevi_projection_eq F B χ κ.2 hu hkK hfac'
  have hL := leviMajorant_projection_eq F (ord_uniformizerUnit F) ε B κ.2 hu hkK hfac'
  have hS : ∀ i, tailSum lam i ≤ 0 := tailSum_nonpos (ord_uniformizerUnit F) hlow hdiag hu hk hn
  have hglue := (omegaLevi_apply F B χ (B.generalSemidirectDecomposition.projection q)).symm
  have hT : omegaLevi F B χ (torusLevi F B fun a => uniformizerUnit F ^ lam a) =
      ∏ a, omegaUnif F B χ a ^ lam a :=
    map_torus_eq_prod ((omegaLevi F B χ).comp (torusLevi F B)) lam
  calc _ = (((omegaLevi F B χ (B.generalSemidirectDecomposition.projection q) : ℝ≥0ˣ) :
          ℝ≥0) : ℝ) * leviMajorant F (ord_uniformizerUnit F) ε B
            (B.generalSemidirectDecomposition.projection q) := by
        rw [← mul_assoc, hglue]
    _ = (((∏ a, temperedUnif F ε B χ a ^ lam a : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
        rw [hω, hL, prod_rpow_degree_eq, hT, ← NNReal.coe_mul, ← Units.val_mul,
          ← Finset.prod_mul_distrib]
        simp only [temperedUnif, _root_.mul_zpow]
    _ ≤ (((sphericalChar β (Multiplicative.ofAdd lam) : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
        prod_zpow_le_sphericalChar _ β lam hS hβ
    _ = _ := by
        unfold spherical
        rw [ENNReal.coe_toReal]

/-! ### The tempered decay region and local decay -/

theorem increment_temperedUnif_inv_val (χ : unramifiedCharacters (leviNorms F B))
    (k : Fin (m + 1)) :
    ((((increment (temperedUnif F ε B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      ((((increment (omegaUnif F B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) *
        ((((increment (blockWeight F ε B) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  have h : temperedUnif F ε B χ = omegaUnif F B χ * blockWeight F ε B := rfl
  rw [h, increment_mul, mul_inv, Units.val_mul, NNReal.coe_mul]

theorem continuous_increment_temperedUnif_inv (k : Fin (m + 1)) :
    Continuous fun χ : unramifiedCharacters (leviNorms F B) =>
      ((((increment (temperedUnif F ε B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  simp only [increment_temperedUnif_inv_val]
  exact (continuous_increment_inv F B k).mul continuous_const

/-- The root values of a continuous family of comparison characters are continuous. -/
theorem continuous_rootValue_sphericalChar {X : Type*} [TopologicalSpace X]
    (β : X → Fin (m + 1) → ℝ≥0ˣ) (hβ : ∀ k, Continuous fun x => ((β x k : ℝ≥0) : ℝ))
    {i j : Fin (m + 1)} (hij : i < j) :
    Continuous fun x =>
      (((rootValue F.Carrier (sphericalChar (β x)) i j : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  simp only [rootValue_sphericalChar _ hij, Units.val_mul, NNReal.coe_mul, Units.coe_prod,
    NNReal.coe_prod]
  refine Continuous.mul (continuous_finsetProd _ fun k _ => ?_) continuous_const
  by_cases h : i < k ∧ k ≤ j
  · simp only [ite_eq_left h]
    exact hβ k
  · simp only [ite_eq_right h, Units.val_one, NNReal.coe_one]
    exact continuous_const

/-- The root condition defines an open set along a continuous family of comparison
characters. -/
theorem isOpen_rootCondition {X : Type*} [TopologicalSpace X] (τ : Equiv.Perm (Fin (m + 1)))
    (β : X → Fin (m + 1) → ℝ≥0ˣ) (hβ : ∀ k, Continuous fun x => ((β x k : ℝ≥0) : ℝ)) :
    IsOpen {x | RootCondition F.Carrier τ (sphericalChar (β x))} := by
  have h : {x | RootCondition F.Carrier τ (sphericalChar (β x))} =
      ⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1), {x | i < j → τ j < τ i →
        (((rootValue F.Carrier (sphericalChar (β x)) i j : ℝ≥0ˣ) : ℝ≥0) : ℝ) < 1} := by
    ext x
    simp only [RootCondition, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ =>
      imp_congr_right fun _ => ?_
    rw [← Units.val_lt_val, Units.val_one, ← NNReal.coe_lt_coe, NNReal.coe_one]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · by_cases hτ : τ j < τ i
    · simp only [hij, hτ, true_implies]
      exact isOpen_lt (continuous_rootValue_sphericalChar F β hβ hij) continuous_const
    · simp only [hτ, false_implies, implies_true, Set.ofPred_true, isOpen_univ]
  · simp only [hij, false_implies, Set.ofPred_true, isOpen_univ]

/-- The comparison exponents `β_k = c (ψ_k / ψ_{k-1})⁻¹`, `ψ = temperedUnif χ`. -/
def temperedBeta (c : ℝ≥0ˣ) (χ : unramifiedCharacters (leviNorms F B)) (k : Fin (m + 1)) :
    ℝ≥0ˣ :=
  (increment (temperedUnif F ε B χ) k)⁻¹ * c

theorem continuous_temperedBeta (c : ℝ≥0ˣ) (k : Fin (m + 1)) :
    Continuous fun χ : unramifiedCharacters (leviNorms F B) =>
      ((temperedBeta F ε B c χ k : ℝ≥0) : ℝ) := by
  simp only [temperedBeta, Units.val_mul, NNReal.coe_mul]
  exact (continuous_increment_temperedUnif_inv F ε B k).mul continuous_const

/-- The characters whose tempered comparison character satisfies the Gindikin–Karpelevich root
condition for `τ = B.blockPermutation σ⁻¹`. -/
def temperedRegion (c : ℝ≥0ˣ) : Set (unramifiedCharacters (leviNorms F B)) :=
  {χ | RootCondition F.Carrier (B.blockPermutation σ⁻¹) (sphericalChar (temperedBeta F ε B c χ))}

theorem isOpen_temperedRegion (c : ℝ≥0ˣ) : IsOpen (temperedRegion F ε B σ c) :=
  isOpen_rootCondition F _ _ (continuous_temperedBeta F ε B c)

/-- The spherical majorant attached to `χ₀`. -/
def temperedMajorant (c : ℝ≥0ˣ) (χ₀ : unramifiedCharacters (leviNorms F B))
    (q : Plancherel.StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) : ℝ :=
  (spherical (ord_uniformizerUnit F) (sphericalChar (temperedBeta F ε B c χ₀))
    ((decayRep F B σ q : targetRadical F B σ) : GeneralLinear (m + 1) F.Carrier)).toReal

theorem integrable_temperedMajorant [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (c : ℝ≥0ˣ)
    {χ₀ : unramifiedCharacters (leviNorms F B)} (hχ₀ : χ₀ ∈ temperedRegion F ε B σ c) :
    letI : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
    Integrable (temperedMajorant F ε B σ c χ₀)
      (inversionMeasure F.canonicalTopologicalData B μ σ) :=
  integrable_spherical_inversionSection F B σ μ _ hχ₀

/-- The neighbourhood of `χ₀` on which the inverse increments of `temperedUnif` grow by a factor
less than `c`. -/
def temperedNbhd (c : ℝ≥0ˣ) (χ₀ : unramifiedCharacters (leviNorms F B)) :
    Set (unramifiedCharacters (leviNorms F B)) :=
  {χ | ∀ k : Fin (m + 1), ((((increment (temperedUnif F ε B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) <
    ((c : ℝ≥0) : ℝ) * ((((increment (temperedUnif F ε B χ₀) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ)}

theorem temperedNbhd_mem_nhds (c : ℝ≥0ˣ) (hc : 1 < ((c : ℝ≥0) : ℝ))
    (χ₀ : unramifiedCharacters (leviNorms F B)) : temperedNbhd F ε B c χ₀ ∈ 𝓝 χ₀ := by
  refine IsOpen.mem_nhds ?_ fun k => ?_
  · have h : temperedNbhd F ε B c χ₀ = ⋂ k : Fin (m + 1), {χ |
        ((((increment (temperedUnif F ε B χ) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) <
          ((c : ℝ≥0) : ℝ) * ((((increment (temperedUnif F ε B χ₀) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ)} := by
      ext χ
      simp only [temperedNbhd, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_increment_temperedUnif_inv F ε B k) continuous_const
  · have hpos : 0 < ((((increment (temperedUnif F ε B χ₀) k)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (Units.zero_lt _)
    exact lt_mul_of_one_lt_left hpos hc

/-- **Local decay for tempered blocks.** For `c > 1`, the weights `|δ_P^{1/2} χ| · leviMajorant`
decay along the representatives against the spherical majorant of `χ₀`, uniformly on a
neighbourhood of `χ₀`. -/
theorem isLocallyUniformQuotientDecayOn_tempered (c : ℝ≥0ˣ) (hc : 1 < ((c : ℝ≥0) : ℝ))
    (χ₀ : unramifiedCharacters (leviNorms F B)) :
    IsLocallyUniformQuotientDecayOn B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (compactOpen F (m + 1)) (leviNorms F B)
      (targetRadical F B σ) (decayRep F B σ) (leviMajorant F (ord_uniformizerUnit F) ε B)
      (temperedMajorant F ε B σ c χ₀) {χ₀} := by
  intro χ₁ hχ₁
  rw [Set.mem_singleton_iff] at hχ₁
  subst hχ₁
  refine ⟨temperedNbhd F ε B c χ₁, temperedNbhd_mem_nhds F ε B c hc χ₁, 1,
    fun χ hχ q p κ hfac => ?_⟩
  rw [one_mul]
  refine temperedWeight_le_spherical F ε B σ χ ((inversionQuotientChart F B σ).symm q) p κ hfac
    (temperedBeta F ε B c χ₁) fun i => ?_
  have h := hχ i
  rw [temperedBeta, ← NNReal.coe_le_coe, Units.val_mul, NNReal.coe_mul, mul_comm]
  exact h.le

end Blocks

end Langlands.NormalizedIntertwining.TemperedStrict
