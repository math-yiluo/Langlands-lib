import Langlands.Covering.KazhdanPatterson.KPTameShellCutoff
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleHilbertShell
import Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerProof
import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.KTheory.HilbertNormResidueMilnorK2
import Langlands.KTheory.MilnorK2Laws

/-! # Simple intertwiners on tame, unit-symmetric principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped NNReal ValuativeRel commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}

/-- The uniformizer `ϖ` as a unit. -/
local notation "ϖ₀" => Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

section Conjugation

variable {D₀ : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}

/-- If `σ` has a normalized integral splitting, conjugation `x ↦ g⁻¹ x g` by any lift `g` of the
permutation matrix of `w` sends the distinguished lift of an integral diagonal matrix `diag(t)` to
the distinguished lift of `diag(t ∘ w)`, with no coefficient. -/
theorem torusPermutationConj_torusSection (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn)
    {w : Equiv.Perm (Fin (r + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F w) {t : Fin (r + 1) → Fˣ}
    (ht : ∀ j, t j ∈ FML.unitGroup F) :
    torusPermutationConj σ hg (torusSection σ t) = torusSection σ (t ∘ w) := by
  have hg₀ : projection σ (sectionMap σ (permutation (r + 1) F w)) = permutation (r + 1) F w :=
    NormalizedTwoCocycle.Extension.projection_sectionMap σ _
  rw [torusPermutationConj_eq σ hg hg₀]
  apply Subtype.ext
  rw [torusPermutationConj_apply_coe, torusSection_coe, torusSection_coe]
  obtain ⟨kt, hkt⟩ := hD₀.sectionMap_diagonalUnits_mem ht
  let kw := hD₀.baseElement _ (GeneralLinear.PositiveSpherical.permutation_mem_maximalCompact w)
  have hkw : D₀.lift kw = sectionMap σ (permutation (r + 1) F w) :=
    hD₀.lift_baseElement_permutation w
  have hktv : (kt : GeneralLinear (r + 1) F) = diagonalUnits t := by
    have h := D₀.projects kt
    rw [hkt, NormalizedTwoCocycle.Extension.projection_sectionMap] at h
    exact h.symm
  have hkwv : (kw : GeneralLinear (r + 1) F) = permutation (r + 1) F w := rfl
  have hval : ((kw⁻¹ * kt * kw : D₀.base) : GeneralLinear (r + 1) F) = diagonalUnits (t ∘ w) := by
    change (kw : GeneralLinear (r + 1) F)⁻¹ * kt * kw = _
    rw [hktv, hkwv, permutation_inv_mul_diagonalUnits_mul]
  have hlift : D₀.lift (kw⁻¹ * kt * kw) = sectionMap σ (diagonalUnits (t ∘ w)) := by
    rw [hD₀.2.1 _ ⟨t ∘ w, hval⟩, hval]
  rw [← hkw, ← hkt, ← map_inv, ← map_mul, ← map_mul, hlift]

end Conjugation

variable {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

namespace KPPrincipalSeriesCharacter

/-- An inducing datum is *tame and unit-symmetric* for the parameter `c` if its inducing subgroup
is the tame subgroup `kpTameInducingSubgroup σ c` of §I.1 and its character on the distinguished
lifts of the integral diagonal matrices `diag(t)` is `η(t₁ ⋯ t_{r+1})` for a character `η` of
`Fˣ`. -/
def IsTameUnitSymmetric (P : KPPrincipalSeriesCharacter σ D ε) (c : ℤ) : Prop :=
  P.subgroup = kpTameInducingSubgroup σ c ∧
    ∃ η : Fˣ →* ℂˣ, ∀ (t : Fin (r + 1) → Fˣ) (htP : torusSection σ t ∈ P.subgroup),
      (∀ j, t j ∈ FML.unitGroup F) → P.character ⟨_, htP⟩ = η (∏ j, t j)

variable {P : KPPrincipalSeriesCharacter σ D ε} {c : ℤ}

theorem IsTameUnitSymmetric.torusSection_mem (hP : P.IsTameUnitSymmetric c)
    {t : Fin (r + 1) → Fˣ} (ht : ∀ j, t j ∈ FML.unitGroup F) : torusSection σ t ∈ P.subgroup := by
  rw [hP.1]
  exact torusSection_mem_kpTameInducingSubgroup σ c ht

variable {D₀ : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}

/-- The Weyl pullback of a tame, unit-symmetric datum is tame and unit-symmetric. -/
theorem IsTameUnitSymmetric.weylTwist (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn)
    (hP : P.IsTameUnitSymmetric c) {w : Equiv.Perm (Fin (r + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F w) : (P.weylTwist hg).IsTameUnitSymmetric c := by
  obtain ⟨η, hη⟩ := hP.2
  refine ⟨?_, η, fun t htP ht => ?_⟩
  · change P.subgroup.comap (torusPermutationConj σ hg).toMonoidHom = _
    rw [hP.1, kpTameInducingSubgroup_comap_torusPermutationConj]
  · have htw : ∀ j, (t ∘ w) j ∈ FML.unitGroup F := fun j => ht (w j)
    have he := torusPermutationConj_torusSection hD₀ hg ht
    have h1 : (P.weylTwist hg).character ⟨_, htP⟩ =
        P.character ⟨torusSection σ (t ∘ w), hP.torusSection_mem htw⟩ := by
      change P.character _ = _
      exact congrArg P.character (Subtype.ext he)
    rw [h1, hη _ _ htw]
    exact congrArg η (Equiv.prod_comp w t)

/-- On a tame, unit-symmetric datum, the hypothesis `KPSimpleUnitsCompatible` of the simple shell
integrals holds for every simple reflection. -/
theorem IsTameUnitSymmetric.kpSimpleUnitsCompatible (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn)
    (hP : P.IsTameUnitSymmetric c) (i : Fin r) {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i)) :
    KPSimpleUnitsCompatible P i hg := by
  obtain ⟨η, hη⟩ := hP.2
  intro u hu
  have hu' : u ∈ FML.unitGroup F := (FML.mem_unitGroup_iff_ord_eq_zero F u).mpr hu
  let t : Fin (r + 1) → Fˣ := Pi.mulSingle i.castSucc u
  have ht : ∀ j, t j ∈ FML.unitGroup F := fun j => by
    by_cases hj : j = i.castSucc
    · rw [hj]
      simpa [t] using hu'
    · simp only [t, Pi.mulSingle_eq_of_ne hj]
      exact Subgroup.one_mem _
  have htw : ∀ j, (t ∘ simpleSwap i) j ∈ FML.unitGroup F := fun j => ht _
  have he := torusPermutationConj_torusSection hD₀ hg ht
  have hx'P : torusPermutationConj σ hg (torusSection σ t) ∈ P.subgroup := by
    rw [he]
    exact hP.torusSection_mem htw
  refine ⟨torusSection σ t, torusUnits_torusSection σ t, hP.torusSection_mem ht, hx'P, ?_⟩
  have h1 : P.character ⟨_, hx'P⟩ =
      P.character ⟨torusSection σ (t ∘ simpleSwap i), hP.torusSection_mem htw⟩ :=
    congrArg P.character (Subtype.ext he)
  rw [h1, hη _ _ htw, hη _ _ ht]
  exact congrArg η (Equiv.prod_comp (simpleSwap i) t)

end KPPrincipalSeriesCharacter

section Volumes

variable [MeasurableSpace F] [BorelSpace F]

/-- The lattice `𝔭^k` is the disjoint union of `𝔭^{k+1}` and the shell of order `k`, which
consists of `q - 1` translates of `𝔭^{k+1}`; so `vol(𝔭^k) = q vol(𝔭^{k+1})`. -/
theorem measureReal_lattice_eq_mul_succ [Fintype 𝓀[F]] (μF : Measure F) [μF.IsAddHaarMeasure]
    (k : ℤ) :
    μF.real (FML.lattice F k : Set F) =
      (LocalField.residueCardinality F : ℝ) * μF.real (FML.lattice F (k + 1) : Set F) := by
  classical
  have hsub := lattice_subset_lattice (F := F) (by omega : k ≤ k + 1)
  have hfin : μF (FML.lattice F k : Set F) ≠ ⊤ := (isCompact_lattice k).measure_lt_top.ne
  have hdiff := measureReal_sdiff hsub (isOpen_lattice (k + 1)).measurableSet hfin
  rw [← ordShell_eq_diff] at hdiff
  have h := setIntegral_ordShell_eq_finsum μF k (fun _ => (1 : ℂ)) (fun _ _ _ _ => rfl)
  rw [setIntegral_const, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_units, nsmul_eq_mul, mul_one, hdiff] at h
  have hq : LocalField.residueCardinality F = Fintype.card 𝓀[F] := Nat.card_eq_fintype_card
  have h1 : 1 ≤ Fintype.card 𝓀[F] := Fintype.card_pos
  have h' : (μF.real (FML.lattice F k : Set F) - μF.real (FML.lattice F (k + 1) : Set F) : ℝ) =
      μF.real (FML.lattice F (k + 1) : Set F) * ((Fintype.card 𝓀[F] : ℝ) - 1) := by
    have h2 := congrArg Complex.re h
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_one, mul_zero, sub_zero, Complex.natCast_re, Complex.natCast_im] at h2
    rw [Nat.cast_sub h1, Nat.cast_one] at h2
    linarith
  rw [hq]
  linarith

/-- `vol(𝔭^k) = q^m vol(𝔭^{k+m})` for `m ≥ 0`. -/
theorem measureReal_lattice_eq_pow_mul [Fintype 𝓀[F]] (μF : Measure F) [μF.IsAddHaarMeasure]
    (k : ℤ) (m : ℕ) :
    μF.real (FML.lattice F k : Set F) =
      (LocalField.residueCardinality F : ℝ) ^ m * μF.real (FML.lattice F (k + m) : Set F) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hk : k + (m : ℤ) + 1 = k + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [ih, measureReal_lattice_eq_mul_succ μF (k + m), hk, pow_succ]
    ring

end Volumes

section HilbertSigns

/-- In a group, if `s^n = 1` and `s^2 = 1`, then `s^a = s^b` whenever `a - b ∈ nℤ + 2ℤ`. -/
theorem zpow_eq_zpow_of_pow_eq_one_of_sq_eq_one {G : Type*} [Group G] {s : G} {n : ℕ}
    (hn : s ^ n = 1) (h2 : s ^ 2 = 1) {a b : ℤ} {k l : ℤ} (hab : a - b = n * k + 2 * l) :
    s ^ a = s ^ b := by
  have h : s ^ (a - b) = 1 := by
    rw [hab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, hn, one_zpow, one_mul]
    exact_mod_cast (by rw [zpow_ofNat, h2, one_zpow] : (s ^ (2 : ℤ)) ^ l = 1)
  rwa [zpow_sub, mul_inv_eq_one] at h

/-- The integers `j₀ = kpSurvivingShellIndex n e` and `j₁ = kpSurvivingShellIndex n (e + 2(j₀+1))`
satisfy `j₀ + j₁ + 2 = n` unless `n ∣ e - 1`. -/
theorem kpSurvivingShellIndex_add_add_two {n : ℕ} [NeZero n] {e : ℤ} (hfree : ¬ (n : ℤ) ∣ e - 1) :
    ((kpSurvivingShellIndex n e : ℕ) : ℤ) +
        ((kpSurvivingShellIndex n (e + 2 * ((kpSurvivingShellIndex n e : ℕ) + 1)) : ℕ) : ℤ) + 2 =
      n := by
  set j₀ := kpSurvivingShellIndex n e with hj₀
  set j₁ := kpSurvivingShellIndex n (e + 2 * ((j₀ : ℕ) + 1)) with hj₁
  have h₀ : (n : ℤ) ∣ e + ((j₀ : ℕ) : ℤ) := (dvd_add_iff_eq_kpSurvivingShellIndex e j₀).mpr rfl
  have h₁ : (n : ℤ) ∣ e + 2 * (((j₀ : ℕ) : ℤ) + 1) + ((j₁ : ℕ) : ℤ) := by
    exact (dvd_add_iff_eq_kpSurvivingShellIndex (e + 2 * ((j₀ : ℕ) + 1)) j₁).mpr rfl
  have hdiv : (n : ℤ) ∣ ((j₀ : ℕ) : ℤ) + ((j₁ : ℕ) : ℤ) + 2 := by
    have := dvd_sub h₁ h₀
    have e' : e + 2 * (((j₀ : ℕ) : ℤ) + 1) + ((j₁ : ℕ) : ℤ) - (e + ((j₀ : ℕ) : ℤ)) =
        ((j₀ : ℕ) : ℤ) + ((j₁ : ℕ) : ℤ) + 2 := by ring
    rwa [e'] at this
  obtain ⟨k, hk⟩ := hdiv
  have hn0 : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have hj₀lt : ((j₀ : ℕ) : ℤ) < n := by exact_mod_cast j₀.isLt
  have hj₁lt : ((j₁ : ℕ) : ℤ) < n := by exact_mod_cast j₁.isLt
  have hj₀0 : (0 : ℤ) ≤ ((j₀ : ℕ) : ℤ) := by positivity
  have hj₁0 : (0 : ℤ) ≤ ((j₁ : ℕ) : ℤ) := by positivity
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0 := not_lt.mp hk0
    nlinarith
  have hk3 : k < 2 := by
    by_contra hk2
    have hk2 := not_lt.mp hk2
    have h2n : (n : ℤ) * k ≥ n * 2 := by nlinarith
    -- then j₀ = j₁ = n - 1
    have hj₀' : ((j₀ : ℕ) : ℤ) = n - 1 := by nlinarith
    apply hfree
    obtain ⟨m, hm⟩ := h₀
    exact ⟨m - 1, by rw [hj₀'] at hm; linear_combination hm⟩
  have hk1 : k = 1 := by omega
  rw [hk, hk1, mul_one]

end HilbertSigns

section HilbertCharacters

variable {n : ℕ} (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

/-- The residual Hilbert characters are multiplicative in the first variable. -/
theorem hilbertResidueMulChar_mul (a a' : Fˣ) :
    hilbertResidueMulChar ε hn hn1 H hA a * hilbertResidueMulChar ε hn hn1 H hA a' =
      hilbertResidueMulChar ε hn hn1 H hA (a * a') := by
  refine MulChar.ext fun c => ?_
  rw [MulChar.coeToFun_mul, Pi.mul_apply, hilbertResidueMulChar_apply,
    hilbertResidueMulChar_apply, hilbertResidueMulChar_apply, map_mul, MonoidHom.mul_apply,
    map_mul, Units.val_mul]

/-- The value of the residual Hilbert character at `-1` is `ε(H(a, -1))`. -/
theorem hilbertResidueMulChar_neg_one (a : Fˣ) :
    hilbertResidueMulChar ε hn hn1 H hA a (-1) = ((ε.val (H a (-1)) : ℂˣ) : ℂ) := by
  have h1 : ((-1 : 𝓀[F]ˣ) : 𝓀[F]) = -1 := by rw [Units.val_neg, Units.val_one]
  rw [← h1, hilbertResidueMulChar_apply]
  have hres : IsLocalRing.residue 𝒪[F] ⟨residueLift ((-1 : 𝓀[F]ˣ) : 𝓀[F]), residueLift_mem _⟩ =
      IsLocalRing.residue 𝒪[F] (-1) := by
    rw [residue_residueLift, h1, map_neg, map_one]
  have hord : FML.ord F (((-1 : 𝒪[F]) : 𝒪[F]) : F) = 0 := by
    have : (((-1 : 𝒪[F]) : 𝒪[F]) : F) = -1 := by push_cast; rfl
    rw [this, FML.ord_neg, FML.ord_one]
  have hp := le_ord_mul_inv_sub_one_of_residue_eq hres hord
  have hp' : ((1 : ℤ) : WithTop ℤ) ≤
      FML.ord F (((residueLiftUnit (-1) * (-1 : Fˣ)⁻¹ : Fˣ) : F) - 1) := by
    have e1 : ((residueLiftUnit (-1) * (-1 : Fˣ)⁻¹ : Fˣ) : F) =
        residueLift ((-1 : 𝓀[F]ˣ) : 𝓀[F]) * (((-1 : 𝒪[F]) : 𝒪[F]) : F)⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, residueLiftUnit_val, Units.val_neg,
        Units.val_one]
      push_cast
      rfl
    rw [e1]
    exact hp
  have h2 := eq_one_of_le_ord_sub_one hn hn1 hA (H a) hp'
  have h3 : H a (residueLiftUnit (-1)) = H a (-1) := by
    calc H a (residueLiftUnit (-1)) =
        H a (residueLiftUnit (-1) * (-1 : Fˣ)⁻¹) * H a (-1) := by
          rw [← map_mul, inv_mul_cancel_right]
      _ = H a (-1) := by rw [h2, one_mul]
  rw [h3]

end HilbertCharacters

section HilbertSign

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
/-- The Steinberg relation `H(a, -a) = 1` for the Hilbert symbol and its inverse. -/
theorem hilbert_neg_self (a : Fˣ) : H a (-a) = 1 := by
  have h : KTheory.hilbertNormResiduePairing hζ a (-a) = 1 := by
    rw [KTheory.hilbertNormResiduePairing_apply]
    exact (KTheory.hilbertNormResidueSteinbergSymbol hζ).neg_self a
  rcases hH with rfl | rfl
  · exact h
  · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, h, inv_one]

include hH in
/-- **The sign identity of a free pair** (tame case). Let `ord a = e`, and let `j₀, j₁` be
integers with `n ∣ e + j₀` and `j₀ + j₁ + 2 = n`. Then
`H(a ϖ⁻¹, -1) H(ϖ, ϖ^{-(j₀+1)}) = H(ϖ^{-j₁}, ϖ^{-(j₀+1)})`. Both sides are powers of
`s = H(ϖ, -1)`, which satisfies `s² = 1`, and `H(ϖ, ϖ) = s` by the Steinberg relation; the
exponents differ by `n (m - j₀ - 1) + j₀ (j₀ + 1)` where `e + j₀ = n m`. -/
theorem hilbert_sign_identity (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hres : (n : 𝓀[F]) ≠ 0)
    (a : Fˣ) {e : ℤ} (ha : FML.ord F (a : F) = e) {j₀ j₁ : ℤ} (h0 : (n : ℤ) ∣ e + j₀)
    (h01 : j₀ + j₁ + 2 = n) :
    H (a * ϖ₀⁻¹) (-1) * H ϖ₀ (ϖ₀ ^ (-(j₀ + 1))) = H (ϖ₀ ^ (-j₁)) (ϖ₀ ^ (-(j₀ + 1))) := by
  set s := H ϖ₀ (-1) with hs
  have hs2 : s ^ 2 = 1 := by rw [hs, ← map_pow, neg_one_sq, map_one]
  have hsn : s ^ n = 1 := hA s
  have hsinv : s⁻¹ = s := by
    rw [inv_eq_iff_mul_eq_one, ← sq, hs2]
  have hππ : H ϖ₀ ϖ₀ = s := by
    have h1 := hilbert_neg_self hζ hH ϖ₀
    rw [show -ϖ₀ = (-1) * ϖ₀ by rw [neg_one_mul], map_mul] at h1
    rw [← hsinv]
    exact eq_inv_of_mul_eq_one_right h1
  have hord : ∀ k : ℤ, FML.ord F ((ϖ₀ ^ k : Fˣ) : F) = (k : WithTop ℤ) := fun k => by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
    exact ord_uniformizer_zpow k
  let a₀ : Fˣ := a * ϖ₀ ^ (-e)
  have ha₀ : FML.ord F (a₀ : F) = ((0 : ℤ) : WithTop ℤ) := by
    rw [Units.val_mul, FML.ord_mul, ha, hord, ← WithTop.coe_add, add_neg_cancel]
  have hneg : (-1 : Fˣ) ∈ FML.unitGroup F := by
    rw [FML.mem_unitGroup_iff_ord_eq_zero, Units.val_neg, Units.val_one, FML.ord_neg, FML.ord_one]
  have h1 : H a₀ (-1) = 1 :=
    (hilbert_forall_unitGroup_eq_one_iff hζ hH hres a₀ ha₀).mpr (dvd_zero _) _ hneg
  have hL : H (a * ϖ₀⁻¹) (-1) = s ^ (e - 1) := by
    have he : a * ϖ₀⁻¹ = a₀ * ϖ₀ ^ (e - 1) := by
      simp only [a₀, zpow_sub, zpow_neg, zpow_one]
      group
    rw [he, map_mul, MonoidHom.mul_apply, h1, one_mul, map_zpow, MonoidHom.zpow_apply]
  have hR : ∀ A B : ℤ, H (ϖ₀ ^ A) (ϖ₀ ^ B) = s ^ (A * B) := fun A B => by
    rw [map_zpow, map_zpow H, MonoidHom.zpow_apply, hππ, ← zpow_mul]
  have hM : H ϖ₀ (ϖ₀ ^ (-(j₀ + 1))) = s ^ (-(j₀ + 1)) := by
    rw [map_zpow, hππ]
  rw [hL, hM, hR, ← zpow_add]
  obtain ⟨m, hm⟩ := h0
  obtain ⟨l, hl⟩ := Int.even_mul_succ_self j₀
  refine zpow_eq_zpow_of_pow_eq_one_of_sq_eq_one hsn hs2 (k := m - j₀ - 1) (l := l) ?_
  have hj₁ : j₁ = n - 2 - j₀ := by linarith
  have he : e = n * m - j₀ := by linarith
  rw [hj₁, he]
  linear_combination hl

end HilbertSign

section Exceptional

variable [NeZero n] (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin r)
  {g : σ.Extension} (hg : projection σ g = permutation (r + 1) F (simpleSwap i))

set_option maxHeartbeats 1000000 in
omit [NeZero n] in
/-- At a power of the uniformizer, the shell function is a torus evaluation:
`Φ(ϖ^k) = q^k v(b' γ_{ϖ^k})`. -/
theorem kpSimpleShellFunction_uniformizer_zpow (b : T̃) (v : P.torusRepresentation.obj.obj)
    (k : ℤ) :
    letI := D.topology
    kpSimpleShellFunction hn P i hg b v (LocalField.uniformizer F ^ k) =
      (LocalField.residueCardinality F : ℂ) ^ k *
        P.torusEvaluation (torusPermutationConj σ hg b * kpSimpleGaussTorus hn i hg (ϖ₀ ^ k)) v := by
  let : TopologicalSpace σ.Extension := D.topology
  have h1 : LocalField.uniformizer F ^ k = ((ϖ₀ ^ k : Fˣ) : F) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hres : ((BaseChange.residueAbsoluteNNReal F ((ϖ₀ ^ k : Fˣ) : F) : ℝ)) =
      (LocalField.residueCardinality F : ℝ) ^ (-k) := by
    change LocalField.residueNormalizedAbsoluteValue F _ = _
    rw [← h1]
    exact LocalField.residueNormalizedAbsoluteValue_of_ord_eq F (ord_uniformizer_zpow k)
  have hN : ((((LocalFieldData.ofInstances F).normalizedAbsUnits (ϖ₀ ^ k)⁻¹ : ℝ≥0) : ℝ) : ℂ) =
      (LocalField.residueCardinality F : ℂ) ^ k := by
    rw [map_inv, Units.val_inv_eq_inv_val, normalizedAbsUnits_val, NNReal.coe_inv,
      Complex.ofReal_inv, hres, Complex.ofReal_zpow, Complex.ofReal_natCast, zpow_neg, inv_inv]
  have h2 : kpSimpleShellUnits hn P i hg b v (ϖ₀ ^ k) =
      ((((LocalFieldData.ofInstances F).normalizedAbsUnits (ϖ₀ ^ k)⁻¹ : ℝ≥0) : ℝ) : ℂ) *
        P.torusEvaluation (torusPermutationConj σ hg b)
          (P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn i hg (ϖ₀ ^ k)) v) :=
    kpSimpleShellUnits_eq hn P i hg b (ϖ₀ ^ k) v
  have h3 : kpSimpleShellFunction hn P i hg b v ((ϖ₀ ^ k : Fˣ) : F) =
      kpSimpleShellUnits hn P i hg b v (ϖ₀ ^ k) :=
    kpSimpleShellFunction_units hn P i hg b v (ϖ₀ ^ k)
  rw [h1, h3, h2, hN]
  rfl

set_option maxHeartbeats 1000000 in
omit [NeZero n] in
/-- **Power law of torus evaluations.** `v(b' γ_{yⁿ t}) = χ(y) v(b' γ_t)`, where `χ` is the root
power character of the central character at the root `(i + 1, i)`. -/
theorem torusEvaluation_kpSimpleGaussTorus_pow_mul (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (m : T̃) (y t : Fˣ) :
    letI := D.topology
    ∀ v : P.torusRepresentation.obj.obj,
      P.torusEvaluation (m * kpSimpleGaussTorus hn i hg (y ^ n * t)) v =
        (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) *
          P.torusEvaluation (m * kpSimpleGaussTorus hn i hg t) v := by
  let : TopologicalSpace σ.Extension := D.topology
  intro v
  let ev := P.torusEvaluation m
  let ρ := P.torusRepresentation.obj.representation
  have hpow : ρ (kpSimpleGaussTorus hn i hg (y ^ n * t)) v =
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) •
        ρ (kpSimpleGaussTorus hn i hg t) v :=
    KPPrincipalSeriesCharacter.representation_kpSimpleGaussTorus_pow_mul hn P hg H c hA hσ y t v
  have h3 : ev (ρ (kpSimpleGaussTorus hn i hg (y ^ n * t)) v) =
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) *
        ev (ρ (kpSimpleGaussTorus hn i hg t) v) :=
    (congrArg ev hpow).trans (torusEvaluation_smul P m _ _)
  exact ((P.torusEvaluation_representation m _ v).symm.trans h3).trans
    (congrArg (_ * ·) (P.torusEvaluation_representation m _ v))

omit [NeZero n] in
/-- For an exceptional central character the root power character at `(i + 1, i)` is `|·|⁻¹`. -/
theorem kpRootPowerCharacter_succ_castSucc_apply_of_exceptional (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter) (y : Fˣ) :
    (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) =
      ((LocalField.residueNormalizedAbsoluteValue F (y : F) : ℝ) : ℂ)⁻¹ := by
  rw [kpRootPowerCharacter_succ_castSucc_of_exceptional P H c hA hσ hP i, MonoidHom.zpow_apply,
    Units.val_zpow_eq_zpow_val, kpAbsoluteValueCharacter_apply, Nat.cast_one, zpow_neg, zpow_one]

variable (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (ψ : UnitaryAdditiveCharacter F)

set_option maxHeartbeats 4000000 in
include hH in
/-- **The transpose of a convergent simple intertwiner on a torus evaluation, exceptional
case.** If the central character is exceptional, then with `y = g⁻¹ b g`,
`e = ord (y_i y_{i+1}⁻¹)` and `j₀ = kpSurvivingShellIndex n e`,
`I♯(ev_b) = vol(𝒪) (q⁻¹ g(χ_ϖ⁻¹, ψ_𝓀) ev_{y γ_ϖ} + ev_{y γ_{ϖ^{-j₀}}})`. -/
theorem kpWhittakerTranspose_simple_torusEvaluation_of_exceptional [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    letI : MeasurableSpace F := borel F
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (v : P.torusRepresentation.obj.obj),
      kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b) v =
        (μF.real (FML.lattice F 0 : Set F) : ℂ) *
          ((LocalField.residueCardinality F : ℂ)⁻¹ *
              gaussSum (kpSimpleResidueCharacter ε hn i hg hn1 H hA b ϖ₀)⁻¹
                (residueAddChar ψ.complex hψ0) *
              P.torusEvaluation (torusPermutationConj σ hg b * kpSimpleGaussTorus hn i hg ϖ₀) v +
            P.torusEvaluation (torusPermutationConj σ hg b *
              kpSimpleGaussTorus hn i hg (ϖ₀ ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ)))) v) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : μF.IsAddHaarMeasure := hμF
  intro _ _ μ _ _ _ _ v
  let χ := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc
  let j₀ : ℕ := (kpSurvivingShellIndex n e : ℕ)
  have hq1 : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by exact_mod_cast LocalField.residueCardinality_gt_one F
  have hq0 : (LocalField.residueCardinality F : ℂ) ≠ 0 := by
    have : (LocalField.residueCardinality F : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hχu := kpRootPowerCharacter_succ_castSucc_apply_of_exceptional P i H c hA hσ hP
  have hχ1 : ∀ u : Fˣ, LocalField.residueNormalizedAbsoluteValue F (u : F) = 1 →
      (χ u : ℂ) = 1 := fun u hu => by
    change ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc u : ℂˣ) :
      ℂ) = 1
    rw [hχu, hu, Complex.ofReal_one, inv_one]
  have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  have hRπ : LocalField.residueNormalizedAbsoluteValue F ((ϖ₀⁻¹ : Fˣ) : F) = (LocalField.residueCardinality F : ℝ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀,
      LocalField.residueNormalizedAbsoluteValue_of_ord_one F hπ, inv_inv]
  have hχπ' : (χ ϖ₀⁻¹ : ℂ) = (LocalField.residueCardinality F : ℂ)⁻¹ := by
    change ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc ϖ₀⁻¹ :
      ℂˣ) : ℂ) = _
    rw [hχu, hRπ, Complex.ofReal_natCast]
  have hχπ : ‖(χ ϖ₀⁻¹ : ℂ)‖ < 1 := by
    rw [hχπ', norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hq1
  have h0 := kpWhittakerTranspose_simple_torusEvaluation_eq_of_hilbert hn P i hg hζ hH ψ μF hμF
    hnull I hI b c hA hσ hn1 hχ1 hπ hχπ hJ hψ0 hy hψy he μ v
  have hΦ1 := kpSimpleShellFunction_uniformizer_zpow hn P i hg b v 1
  simp only [zpow_one] at hΦ1
  have hΦ2 := kpSimpleShellFunction_uniformizer_zpow hn P i hg b v (-(j₀ : ℤ))
  have hV2 := measureReal_lattice_eq_pow_mul μF 0 2
  have hVj := measureReal_lattice_eq_pow_mul μF (-(j₀ : ℤ)) j₀
  have hVs := measureReal_lattice_eq_mul_succ μF (-(j₀ : ℤ))
  have hl2 : (0 : ℤ) + ((2 : ℕ) : ℤ) = 2 := by norm_num
  have hl0 : -(j₀ : ℤ) + (j₀ : ℤ) = 0 := neg_add_cancel _
  rw [hl2] at hV2
  rw [hl0] at hVj
  have hcard : ((Fintype.card 𝓀[F] - 1 : ℕ) : ℂ) = (LocalField.residueCardinality F : ℂ) - 1 := by
    have h1 : 1 ≤ Fintype.card 𝓀[F] := Fintype.card_pos
    have hq : LocalField.residueCardinality F = Fintype.card 𝓀[F] := Nat.card_eq_fintype_card
    rw [Nat.cast_sub h1, Nat.cast_one, hq]
  rw [h0, hΦ1, hΦ2, hχπ', hcard]
  generalize P.torusEvaluation (torusPermutationConj σ hg b * kpSimpleGaussTorus hn i hg ϖ₀) v = X
  generalize P.torusEvaluation (torusPermutationConj σ hg b *
    kpSimpleGaussTorus hn i hg (ϖ₀ ^ (-(j₀ : ℤ)))) v = Y
  generalize gaussSum (kpSimpleResidueCharacter ε hn i hg hn1 H hA b ϖ₀)⁻¹
    (residueAddChar ψ.complex hψ0) = G
  generalize μF.real (FML.lattice F 0 : Set F) = V0 at hV2 hVj ⊢
  generalize μF.real (FML.lattice F 2 : Set F) = V2 at hV2 ⊢
  generalize μF.real (FML.lattice F (-(j₀ : ℤ)) : Set F) = Vj at hVj hVs ⊢
  generalize μF.real (FML.lattice F (-(j₀ : ℤ) + 1) : Set F) = Vs at hVs ⊢
  have hV2' : (V2 : ℂ) = (V0 : ℂ) / (LocalField.residueCardinality F : ℂ) ^ 2 := by
    rw [hV2]; push_cast; field_simp
  have hVs' : (Vs : ℂ) = (LocalField.residueCardinality F : ℂ) ^ j₀ * (V0 : ℂ) / (LocalField.residueCardinality F : ℂ) := by
    have h : (Vj : ℂ) = (LocalField.residueCardinality F : ℂ) * (Vs : ℂ) := by rw [hVs]; push_cast; ring
    have h' : (Vj : ℂ) = (LocalField.residueCardinality F : ℂ) ^ j₀ * (V0 : ℂ) := by rw [hVj]; push_cast; ring
    rw [h'] at h
    field_simp
    linear_combination -h
  have hsub : (1 : ℂ) - (LocalField.residueCardinality F : ℂ)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h' : (LocalField.residueCardinality F : ℂ) = 1 := by
      have := congrArg (·⁻¹) h
      simpa using this.symm
    have : (LocalField.residueCardinality F : ℝ) = 1 := by exact_mod_cast h'
    linarith
  simp only [Complex.real_smul, hV2', hVs', zpow_neg, zpow_natCast]
  generalize (LocalField.residueCardinality F : ℂ) = Q at hq0 hsub ⊢
  have hQ1 : Q - 1 ≠ 0 := by
    intro h
    apply hsub
    rw [sub_eq_zero.mp h, inv_one, sub_self]
  field_simp

set_option maxHeartbeats 4000000 in
include hH in
/-- **Fixed classes.** In the exceptional case, if `n ∣ e - 1` (that is, the simple reflection
fixes the class of `b` for the dot action), then `I♯(ev_b) = 0`: the residual character at `ϖ` is
trivial, so the Gauss sum is `-1`, `j₀ = n - 1`, and `v(y γ_ϖ) = q v(y γ_{ϖ^{1-n}})` by the power
law. -/
theorem kpWhittakerTranspose_simple_torusEvaluation_eq_zero_of_dvd [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e)
    (hfix : (n : ℤ) ∣ e - 1) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    letI : MeasurableSpace F := borel F
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (v : P.torusRepresentation.obj.obj),
      kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b) v = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : MeasurableSpace F := borel F
  intro _ _ μ _ _ _ _ v
  have h := kpWhittakerTranspose_simple_torusEvaluation_of_exceptional hn P i hg hζ hH ψ μF hμF
    hnull I hI b c hA hσ hn1 hP hJ hψ0 hy hψy he μ v
  have hχ : kpSimpleResidueCharacter ε hn i hg hn1 H hA b ϖ₀ = 1 := by
    have h1 := (kpSimpleResidueCharacter_zpow_eq_one_iff (ε := ε) hn i hg hζ hH hn1 hA b he
      1).mpr hfix
    simpa only [zpow_one] using h1
  have hG : gaussSum (kpSimpleResidueCharacter ε hn i hg hn1 H hA b ϖ₀)⁻¹
      (residueAddChar ψ.complex hψ0) = -1 := by
    rw [hχ, inv_one]
    exact gaussSum_one_left (residueAddChar_ne_one ψ.complex hψ0 hy hψy)
  have hlt : n - 1 < n := Nat.sub_lt (NeZero.pos n) one_pos
  have hj : ((kpSurvivingShellIndex n e : ℕ) : ℤ) = (n : ℤ) - 1 := by
    have h2 := (dvd_add_iff_eq_kpSurvivingShellIndex e ⟨n - 1, hlt⟩).mp (by
      change (n : ℤ) ∣ e + ((n - 1 : ℕ) : ℤ)
      rw [Nat.cast_pred (NeZero.pos n)]
      obtain ⟨k, hk⟩ := hfix
      exact ⟨k + 1, by linear_combination hk⟩)
    rw [← h2]
    exact Nat.cast_pred (NeZero.pos n)
  have hpow : ϖ₀ ^ n * ϖ₀ ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ)) = ϖ₀ := by
    rw [hj, ← zpow_natCast, ← zpow_add]
    have : (n : ℤ) + -((n : ℤ) - 1) = 1 := by ring
    rw [this, zpow_one]
  have hX := torusEvaluation_kpSimpleGaussTorus_pow_mul hn P i hg H c hA hσ
    (torusPermutationConj σ hg b) ϖ₀ (ϖ₀ ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ))) v
  rw [hpow] at hX
  have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  have hκ : (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc ϖ₀ : ℂ) =
      (LocalField.residueCardinality F : ℂ) := by
    rw [kpRootPowerCharacter_succ_castSucc_apply_of_exceptional P i H c hA hσ hP,
      LocalField.residueNormalizedAbsoluteValue_of_ord_one F hπ, Complex.ofReal_inv, inv_inv,
      Complex.ofReal_natCast]
  have hq0 : (LocalField.residueCardinality F : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast lt_trans zero_lt_one (LocalField.residueCardinality_gt_one F)
    exact_mod_cast this.ne'
  rw [h, hG, hX, hκ]
  field_simp
  ring

/-! ### The partner of a free class -/

omit [NeZero n] in
variable (σ) in
/-- The element `x_u` of the covered torus with coordinate `u = ϖ^{-(j+1)}` at position `i` and
`1` elsewhere (the distinguished lift `torusSection`). -/
abbrev kpSimplePartnerShift (i : Fin r) (j : ℤ) : T̃ :=
  torusSection σ (Pi.mulSingle i.castSucc (ϖ₀ ^ (-(j + 1))))

variable (σ) in
/-- **The partner of a class.** For `b` in the covered torus and an integer `j`, the element
`b₂` with `g⁻¹ b₂ g = (g⁻¹ b g) x' x⁻¹`, where `x = kpSimplePartnerShift σ i j` and
`x' = g⁻¹ x g`. For `j = j₀` the two torus evaluations in `I♯(ev_b)` and in `I♯(ev_{b₂})` are
at the same two classes. -/
def kpSimplePartner (i : Fin r) {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i)) (j : ℤ) (b : T̃) : T̃ :=
  (torusPermutationConj σ hg).symm (torusPermutationConj σ hg b *
    (torusPermutationConj σ hg (kpSimplePartnerShift σ i j) * (kpSimplePartnerShift σ i j)⁻¹))

omit [NeZero n] in
theorem torusPermutationConj_kpSimplePartner (j : ℤ) (b : T̃) :
    torusPermutationConj σ hg (kpSimplePartner σ i hg j b) = torusPermutationConj σ hg b *
      (torusPermutationConj σ hg (kpSimplePartnerShift σ i j) * (kpSimplePartnerShift σ i j)⁻¹) :=
  MulEquiv.apply_symm_apply _ _

omit [NeZero n] in
/-- The simple-root ratio of `g⁻¹ b₂ g` is that of `g⁻¹ b g` times `ϖ^{2(j+1)}`. -/
theorem kpSimplePartner_ratio (j : ℤ) (b : T̃) :
    torusUnits σ (torusPermutationConj σ hg (kpSimplePartner σ i hg j b)) i.castSucc *
        (torusUnits σ (torusPermutationConj σ hg (kpSimplePartner σ i hg j b)) i.succ)⁻¹ =
      torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
        (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ * ϖ₀ ^ (2 * (j + 1)) := by
  have hab := simpleSwap_castSucc_ne_succ i
  have hx' := torusUnits_torusPermutationConj_mulSingle hg
    (torusUnits_torusSection σ (Pi.mulSingle i.castSucc (ϖ₀ ^ (-(j + 1)))))
  rw [torusPermutationConj_kpSimplePartner, map_mul, map_mul, map_inv, hx',
    torusUnits_torusSection]
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hab,
    Pi.mulSingle_eq_of_ne hab.symm, inv_one, mul_one, one_mul]
  rw [zpow_mul, ← zpow_neg]
  group
  exact mul_right_comm _ _ _

/-- A group identity: `x' x⁻¹ γ = [x⁻¹, γ] (x' γ x⁻¹)` when `[x⁻¹, γ]` commutes with `x'`. -/
theorem mul_inv_mul_eq_commutator_mul {G : Type*} [Group G] (x x' γ : G)
    (h : x' * ⁅x⁻¹, γ⁆ = ⁅x⁻¹, γ⁆ * x') :
    x' * x⁻¹ * γ = ⁅x⁻¹, γ⁆ * (x' * γ * x⁻¹) := by
  simp only [commutatorElement_def] at h ⊢
  calc x' * x⁻¹ * γ = x' * (x⁻¹ * γ * x⁻¹⁻¹ * γ⁻¹) * (γ * x⁻¹) := by group
    _ = (x⁻¹ * γ * x⁻¹⁻¹ * γ⁻¹) * x' * (γ * x⁻¹) := by rw [h]
    _ = (x⁻¹ * γ * x⁻¹⁻¹ * γ⁻¹) * (x' * γ * x⁻¹) := by group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
/-- **Shifting the Gauss torus.** If `x` has coordinate `u` at position `i` and `1` elsewhere and
`x' = g⁻¹ x g`, then `x' x⁻¹ γ_t = ι(H(t, u)) γ_{u t}`. -/
theorem mul_inv_mul_kpSimpleGaussTorus (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) (t : Fˣ) :
    torusPermutationConj σ hg x * x⁻¹ * kpSimpleGaussTorus hn i hg t =
      leviCoefficientInclusion σ (BlockShape.singletons (r + 1)) (H t u) *
        kpSimpleGaussTorus hn i hg (u * t) := by
  let ι := leviCoefficientInclusion σ (BlockShape.singletons (r + 1))
  have hxinv : torusUnits σ x⁻¹ = Pi.mulSingle i.castSucc u⁻¹ := by
    rw [map_inv, hx, Pi.mulSingle_inv]
  have hodd : ((-1 : Fˣ) ^ (2 * c + 1)) = -1 := Odd.neg_one_zpow ⟨c, rfl⟩
  have hγi : torusUnits σ (kpSimpleGaussTorus hn i hg t) i.castSucc = -t⁻¹ := by
    rw [torusUnits_kpSimpleGaussTorus]; simp
  have hX : diagonalDeterminant (torusUnits σ (kpSimpleGaussTorus hn i hg t)) ^ (2 * c + 1) /
      torusUnits σ (kpSimpleGaussTorus hn i hg t) i.castSucc = t := by
    rw [diagonalDeterminant_torusUnits_kpSimpleGaussTorus, hodd, hγi, neg_div_neg_eq, one_div,
      inv_inv]
  have hC : ⁅x⁻¹, kpSimpleGaussTorus hn i hg t⁆ = ι (H t u) := by
    rw [← commutatorElement_inv, commutatorElement_kpSimpleGaussTorus hn hg H c hσ hskew t hxinv,
      hX, map_inv, ← map_inv, inv_inv]
  have hcen : ι (H t u) ∈ Subgroup.center T̃ :=
    leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons (r + 1)) σ _
  have hcomm : torusPermutationConj σ hg x * ⁅x⁻¹, kpSimpleGaussTorus hn i hg t⁆ =
      ⁅x⁻¹, kpSimpleGaussTorus hn i hg t⁆ * torusPermutationConj σ hg x := by
    rw [hC]
    exact (Subgroup.mem_center_iff.mp hcen _)
  rw [mul_inv_mul_eq_commutator_mul x _ _ hcomm, hC, kpSimpleGaussTorus_mul_left hn hg hx t]

omit [NeZero n] in
set_option maxHeartbeats 1000000 in
/-- **Torus evaluations at the shifted point.** With `x`, `x'` as in
`mul_inv_mul_kpSimpleGaussTorus`, `v(m x' x⁻¹ γ_t) = ε(H(t, u)) v(m γ_{u t})`. -/
theorem torusEvaluation_mul_inv_mul_kpSimpleGaussTorus (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) (m : T̃) (t : Fˣ) :
    letI := D.topology
    ∀ v : P.torusRepresentation.obj.obj,
      P.torusEvaluation (m * (torusPermutationConj σ hg x * x⁻¹) * kpSimpleGaussTorus hn i hg t) v =
        ((ε.val (H t u) : ℂˣ) : ℂ) * P.torusEvaluation (m * kpSimpleGaussTorus hn i hg (u * t)) v := by
  let : TopologicalSpace σ.Extension := D.topology
  intro v
  have hcen : leviCoefficientInclusion σ (BlockShape.singletons (r + 1)) (H t u) ∈
      Subgroup.center T̃ :=
    leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons (r + 1)) σ _
  have heq : m * (torusPermutationConj σ hg x * x⁻¹) * kpSimpleGaussTorus hn i hg t =
      leviCoefficientInclusion σ (BlockShape.singletons (r + 1)) (H t u) *
        (m * kpSimpleGaussTorus hn i hg (u * t)) := by
    rw [mul_assoc, mul_inv_mul_kpSimpleGaussTorus hn i hg H c hσ hskew hx t, ← mul_assoc,
      Subgroup.mem_center_iff.mp hcen m, mul_assoc]
  have h1 := P.torusEvaluation_mul_left
    ⟨leviCoefficientInclusion σ (BlockShape.singletons (r + 1)) (H t u), P.maximal.center_le hcen⟩
    (m * kpSimpleGaussTorus hn i hg (u * t)) v
  have h2 : P.character
      ⟨leviCoefficientInclusion σ (BlockShape.singletons (r + 1)) (H t u),
        P.maximal.center_le hcen⟩ = ε.val (H t u) := P.coefficient _
  rw [heq]
  refine h1.trans ?_
  rw [h2]

set_option maxHeartbeats 8000000 in
include hH in
/-- **Free pairs.** In the exceptional case, if `n ∤ e - 1` (the simple reflection moves the class
of `b`), then for the partner `b₂ = kpSimplePartner σ i hg j₀ b`,
`I♯(ev_{b₂}) = κ I♯(ev_b)` with `κ = q⁻¹ g(χ_ϖ, ψ_𝓀) ε(H(ϖ, ϖ^{-(j₀+1)}))`. So the images of the
two torus evaluations of a free pair are proportional, and their span has dimension at most one.
The proof combines the two row formulas with `g(χ) g(χ⁻¹) = χ(-1) q` and
`hilbert_sign_identity`. -/
theorem kpWhittakerTranspose_simple_torusEvaluation_kpSimplePartner [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e)
    (hfree : ¬ (n : ℤ) ∣ e - 1) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    letI : MeasurableSpace F := borel F
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (v : P.torusRepresentation.obj.obj),
      kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation
          (kpSimplePartner σ i hg ((kpSurvivingShellIndex n e : ℕ) : ℤ) b)) v =
        ((LocalField.residueCardinality F : ℂ)⁻¹ *
            gaussSum (kpSimpleResidueCharacter ε hn i hg hn1 H hA b ϖ₀)
              (residueAddChar ψ.complex hψ0) *
            ((ε.val (H ϖ₀ (ϖ₀ ^ (-(((kpSurvivingShellIndex n e : ℕ) : ℤ) + 1)))) : ℂˣ) : ℂ)) *
          kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b) v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : MeasurableSpace F := borel F
  intro _ _ μ _ _ _ _ v
  set j₀ : ℕ := (kpSurvivingShellIndex n e : ℕ) with hj₀
  set e₂ : ℤ := e + 2 * ((j₀ : ℤ) + 1) with he₂def
  set j₁ : ℕ := (kpSurvivingShellIndex n e₂ : ℕ) with hj₁
  set u : Fˣ := ϖ₀ ^ (-((j₀ : ℤ) + 1)) with hu
  set x : T̃ := kpSimplePartnerShift σ i (j₀ : ℤ) with hxdef
  set y : T̃ := torusPermutationConj σ hg b with hy_def
  have hj01 : (j₀ : ℤ) + (j₁ : ℤ) + 2 = n := kpSurvivingShellIndex_add_add_two hfree
  have hskew : ∀ a b, H b a = (H a b)⁻¹ := hilbert_swap hζ hH
  have hres := natCast_residue_ne_zero_of_abs_eq_one hn hn1
  have hx : torusUnits σ x = Pi.mulSingle i.castSucc u := torusUnits_torusSection σ _
  -- the order of the partner's ratio
  have he₂ : FML.ord F ((torusUnits σ (torusPermutationConj σ hg (kpSimplePartner σ i hg j₀ b))
      i.castSucc * (torusUnits σ (torusPermutationConj σ hg (kpSimplePartner σ i hg j₀ b))
        i.succ)⁻¹ : Fˣ) : F) = e₂ := by
    rw [kpSimplePartner_ratio, Units.val_mul, FML.ord_mul, he, Units.val_zpow_eq_zpow_val,
      Units.val_mk0, ord_uniformizer_zpow, ← WithTop.coe_add]
  -- the two rows
  have h1 := kpWhittakerTranspose_simple_torusEvaluation_of_exceptional hn P i hg hζ hH ψ μF hμF
    hnull I hI b c hA hσ hn1 hP hJ hψ0 hy hψy he μ v
  have h2 := kpWhittakerTranspose_simple_torusEvaluation_of_exceptional hn P i hg hζ hH ψ μF hμF
    hnull I hI (kpSimplePartner σ i hg j₀ b) c hA hσ hn1 hP hJ hψ0 hy hψy he₂ μ v
  rw [torusPermutationConj_kpSimplePartner] at h2
  -- the shifted evaluations
  have hs1 := torusEvaluation_mul_inv_mul_kpSimpleGaussTorus hn P i hg H c hσ hskew hx y ϖ₀ v
  have hs2 := torusEvaluation_mul_inv_mul_kpSimpleGaussTorus hn P i hg H c hσ hskew hx y
    (ϖ₀ ^ (-(j₁ : ℤ))) v
  have hu1 : u * ϖ₀ = ϖ₀ ^ (-(j₀ : ℤ)) := by
    rw [hu, ← zpow_add_one]; congr 1; ring
  have hu2 : u * ϖ₀ ^ (-(j₁ : ℤ)) = ϖ₀ ^ (1 - (n : ℤ)) := by
    rw [hu, ← zpow_add]; congr 1; linarith
  rw [hu1] at hs1
  rw [hu2] at hs2
  have hpow := torusEvaluation_kpSimpleGaussTorus_pow_mul hn P i hg H c hA hσ y ϖ₀
    (ϖ₀ ^ (1 - (n : ℤ))) v
  have hϖ : ϖ₀ ^ n * ϖ₀ ^ (1 - (n : ℤ)) = ϖ₀ := by
    rw [← zpow_natCast, ← zpow_add]; simp
  have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  have hκ : (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc ϖ₀ : ℂ) =
      (LocalField.residueCardinality F : ℂ) := by
    rw [kpRootPowerCharacter_succ_castSucc_apply_of_exceptional P i H c hA hσ hP,
      LocalField.residueNormalizedAbsoluteValue_of_ord_one F hπ, Complex.ofReal_inv, inv_inv,
      Complex.ofReal_natCast]
  rw [hϖ, hκ] at hpow
  -- the residual characters
  set χ := kpSimpleResidueCharacter ε hn i hg hn1 H hA b ϖ₀ with hχdef
  have hχ₂ : kpSimpleResidueCharacter ε hn i hg hn1 H hA (kpSimplePartner σ i hg j₀ b) ϖ₀ =
      χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simp only [hχdef, kpSimpleResidueCharacter]
    rw [hilbertResidueMulChar_mul]
    refine (hilbertResidueMulChar_eq_one_iff hζ hH ε hn hn1 hA _ (e := 2 * (e + j₀)) ?_).mpr ?_
    · rw [kpSimplePartner_ratio]
      have : ∀ z : Fˣ, (z * ϖ₀ ^ (2 * ((j₀ : ℤ) + 1)) * ϖ₀⁻¹ * (z * ϖ₀⁻¹)) =
          z * z * ϖ₀ ^ (2 * (j₀ : ℤ)) := fun z => by
        have e1 : (2 * ((j₀ : ℤ) + 1)) = ((2 * j₀ + 2 : ℕ) : ℤ) := by push_cast; ring
        have e2 : (2 * (j₀ : ℤ)) = ((2 * j₀ : ℕ) : ℤ) := by push_cast; ring
        rw [e1, e2, zpow_natCast, zpow_natCast]
        apply Units.ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
        have hz := z.ne_zero
        have hϖ := (ϖ₀ : Fˣ).ne_zero
        field_simp
        ring
      rw [this, Units.val_mul, Units.val_mul, FML.ord_mul, FML.ord_mul, he,
        Units.val_zpow_eq_zpow_val, Units.val_mk0, ord_uniformizer_zpow, ← WithTop.coe_add,
        ← WithTop.coe_add]
      congr 1; ring
    · exact dvd_mul_of_dvd_right ((dvd_add_iff_eq_kpSurvivingShellIndex e _).mpr rfl) 2
  have hχ1 : χ ≠ 1 := by
    intro h
    apply hfree
    have := (kpSimpleResidueCharacter_zpow_eq_one_iff (ε := ε) hn i hg hζ hH hn1 hA b he 1).mp
      (by simpa only [zpow_one] using h)
    exact this
  -- Gauss sums
  have hψ1 := residueAddChar_ne_one ψ.complex hψ0 hy hψy
  have hprim := AddChar.IsPrimitive.of_ne_one hψ1
  have hgauss : gaussSum χ⁻¹ (residueAddChar ψ.complex hψ0) *
      gaussSum χ (residueAddChar ψ.complex hψ0) =
        χ (-1) * (LocalField.residueCardinality F : ℂ) := by
    have hc := gaussSum_mul_gaussSum_eq_card hχ1 hprim
    have hm := mul_gaussSum_inv_eq_gaussSum χ⁻¹ (residueAddChar ψ.complex hψ0)
    have hinv : χ⁻¹ (-1) = χ (-1) := by
      rw [MulChar.inv_apply', inv_neg, inv_one]
    have hq : LocalField.residueCardinality F = Fintype.card 𝓀[F] := Nat.card_eq_fintype_card
    rw [hq, ← hc, ← hm, hinv]
    ring
  -- the sign
  have hsign := hilbert_sign_identity hζ hH hA hres
    (torusUnits σ y i.castSucc * (torusUnits σ y i.succ)⁻¹) he
    ((dvd_add_iff_eq_kpSurvivingShellIndex e _).mpr rfl) hj01
  have hχm : χ (-1) = ((ε.val (H (torusUnits σ y i.castSucc * (torusUnits σ y i.succ)⁻¹ *
      ϖ₀⁻¹) (-1)) : ℂˣ) : ℂ) :=
    hilbertResidueMulChar_neg_one ε hn hn1 H hA _
  have hεsign : χ (-1) * ((ε.val (H ϖ₀ u) : ℂˣ) : ℂ) =
      ((ε.val (H (ϖ₀ ^ (-(j₁ : ℤ))) u) : ℂˣ) : ℂ) := by
    rw [hχm, ← Units.val_mul, ← map_mul, hsign]
  -- assemble
  rw [h1, h2, hχ₂, inv_inv, hs1, hs2, hpow]
  have hq0 : (LocalField.residueCardinality F : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast lt_trans zero_lt_one (LocalField.residueCardinality_gt_one F)
    exact_mod_cast this.ne'
  rw [← hεsign]
  generalize P.torusEvaluation (y * kpSimpleGaussTorus hn i hg (ϖ₀ ^ (-(j₀ : ℤ)))) v = X₂
  generalize P.torusEvaluation (y * kpSimpleGaussTorus hn i hg (ϖ₀ ^ (1 - (n : ℤ)))) v = X₃
  generalize gaussSum χ⁻¹ (residueAddChar ψ.complex hψ0) = G₁ at hgauss ⊢
  generalize gaussSum χ (residueAddChar ψ.complex hψ0) = G₂ at hgauss ⊢
  generalize χ (-1) = S at hgauss ⊢
  generalize ((ε.val (H ϖ₀ u) : ℂˣ) : ℂ) = E
  generalize (LocalField.residueCardinality F : ℂ) = Q at hgauss hq0 ⊢
  generalize (μF.real (FML.lattice F 0 : Set F) : ℂ) = V
  have hQ : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hq0
  linear_combination (-(V * E * X₃ * Q⁻¹ ^ 2 * Q)) * hgauss +
    (-(V * S * E * X₃ * (Q⁻¹ * Q + 1))) * hQ

end Exceptional

end Langlands.KazhdanPatterson
