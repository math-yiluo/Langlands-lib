import Langlands.Covering.KazhdanPatterson.KPRealAngleCovariance
import Langlands.Covering.KazhdanPatterson.KPRealCoveredBorelLaw

/-! # Coroot covariance of real covered intertwining integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open MeasureTheory NumberField KTheory Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.HeckeFunctionalEquation Langlands.LocalFactor.Archimedean
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.NormalizedIntertwining.Archimedean
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u v w

variable {m : ℕ}

private theorem inversionJacobian_mul_halfModulus (s : Equiv.Perm (Fin (m + 1)))
    (a : Fin (m + 1) → ℝˣ) :
    kpRealInversionJacobian s a * (∏ k, |(a (s k) : ℝ)| ^ borelRho (m + 1) k) =
      ∏ k, |(a k : ℝ)| ^ borelRho (m + 1) k := by
  let e : InversionRoot s ≃ UnitriangularPatternEntry (weylMinusPattern s⁻¹) :=
    { toFun := fun ij => ⟨⟨ij.val, ij.2.1⟩, ij.2⟩
      invFun := fun ij => ⟨ij.val.val, ij.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : kpRealInversionJacobian s a =
      ∏ ij : UnitriangularPatternEntry (weylMinusPattern s⁻¹),
        |(a ij.val.val.1 : ℝ)| / |(a ij.val.val.2 : ℝ)| := by
    unfold kpRealInversionJacobian
    apply Fintype.prod_equiv e
    intro ij
    rw [abs_mul, abs_inv, mul_inv, inv_inv, div_eq_mul_inv]
    rfl
  rw [he, mul_comm]
  exact prod_rpow_borelRho_comp_perm_mul s (fun k => |(a k : ℝ)|)
    (fun k => abs_pos.mpr (a k).ne_zero)

private theorem corootTuple_eq_adjacent {i j : Fin (m + 1)} (hij : i ≠ j) (x : ℝˣ) :
    kpCorootTuple i j x = adjacentDiagonal ℝ i j x x⁻¹ := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [kpCorootTuple_apply, adjacentDiagonal, Pi.mulSingle_eq_of_ne hij]
  · by_cases hj : k = j
    · subst k
      simp [kpCorootTuple_apply, adjacentDiagonal, hi]
    · simp [kpCorootTuple_apply, adjacentDiagonal, hi, hj]

private theorem corootTuple_comp_perm (s : Equiv.Perm (Fin (m + 1)))
    {i j : Fin (m + 1)} (hij : i ≠ j) (x : ℝˣ) :
    kpCorootTuple i j x ∘ s = kpCorootTuple (s.symm i) (s.symm j) x := by
  rw [corootTuple_eq_adjacent hij, corootTuple_eq_adjacent (s.symm.injective.ne hij)]
  funext k
  have he (a : Fin (m + 1)) : s k = a ↔ k = s.symm a :=
    ⟨fun h => by rw [← h, s.symm_apply_apply], fun h => by rw [h, s.apply_symm_apply]⟩
  simp only [Function.comp_apply, adjacentDiagonal, he]

private theorem prod_abs_rpow_coroot {i j : Fin (m + 1)} (hij : i ≠ j) (x : ℝˣ)
    (l : Fin (m + 1) → ℝ) :
    ∏ k, |((kpCorootTuple i j x k : ℝˣ) : ℝ)| ^ l k = |(x : ℝ)| ^ (l i - l j) := by
  have hx : 0 < |(x : ℝ)| := abs_pos.mpr x.ne_zero
  rw [corootTuple_eq_adjacent hij]
  have he (k : Fin (m + 1)) : |(adjacentDiagonal ℝ i j x x⁻¹ k : ℝ)| ^ l k =
      (if k = i then |(x : ℝ)| ^ l i else 1) * (if k = j then |(x : ℝ)| ^ (-l j) else 1) := by
    by_cases hi : k = i
    · subst k
      simp [adjacentDiagonal, hij]
    · by_cases hj : k = j
      · subst k
        simp [adjacentDiagonal, hi, Units.val_inv_eq_inv_val, abs_inv, Real.rpow_neg hx.le,
          Real.inv_rpow hx.le]
      · simp [adjacentDiagonal, hi, hj]
  rw [Finset.prod_congr rfl (fun k _ => he k), Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _),
    ← Real.rpow_add hx, sub_eq_add_neg]

private theorem inversionJacobian_coroot (s : Equiv.Perm (Fin (m + 1)))
    {i j : Fin (m + 1)} (hij : i ≠ j) (x : ℝˣ) :
    kpRealInversionJacobian s (kpCorootTuple i j x) *
        |(x : ℝ)| ^ (borelRho (m + 1) (s.symm i) - borelRho (m + 1) (s.symm j)) =
      |(x : ℝ)| ^ (borelRho (m + 1) i - borelRho (m + 1) j) := by
  have h := inversionJacobian_mul_halfModulus s (kpCorootTuple i j x)
  change kpRealInversionJacobian s (kpCorootTuple i j x) *
      (∏ k, |((kpCorootTuple i j x ∘ s) k : ℝ)| ^ borelRho (m + 1) k) = _ at h
  rwa [corootTuple_comp_perm s hij, prod_abs_rpow_coroot (s.symm.injective.ne hij),
    prod_abs_rpow_coroot hij] at h

private def corootExpUnit (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_pos t).ne'

private theorem realAnglePositiveCoroot_eq_diagonal {i j : Fin (m + 1)} (hij : i ≠ j) (t : ℝ) :
    realAnglePositiveCoroot i j t = Iwasawa.diagonalUnits (kpCorootTuple i j (corootExpUnit t)) := by
  rw [realAnglePositiveCoroot, corootTuple_eq_adjacent hij, ← show
    corootExpUnit (-t) = (corootExpUnit t)⁻¹ from Units.ext (Real.exp_neg t)]
  rfl

private theorem halfTurn_eq_diagonal {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    blockRotation (m + 1) i Real.pi =
      Iwasawa.diagonalUnits (kpCorootTuple i j (-1 : ℝˣ)) := by
  have hp : (i : ℕ) + 1 < m + 1 := hij ▸ j.isLt
  have hi : ia hp = i := Fin.ext rfl
  have hj : ib hp = j := Fin.ext hij.symm
  have hne : i ≠ j := by omega
  rw [blockRotation_pi hp, hi, hj, corootTuple_eq_adjacent hne]
  apply Units.ext
  rw [Units.val_mul, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply,
    signReflection_val, signReflection_val, Matrix.diagonal_mul_diagonal, Iwasawa.diagonalUnits_val]
  congr 1
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [adjacentDiagonal, hki, hkj, hne, hne.symm]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsReal) (χ : HeckeCharacter K)
  [TopologicalSpace D.cocycle.Extension]
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  {W : Type v} [Group W] {q : W →* GeneralLinear (m + 1) ℝ}
  (hn : (n : ℝ) ≠ 0) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center W)
  (hk : ∀ z ∈ q.ker, z ^ n = 1) (ι : W →* D.cocycle.Extension)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v₀)

private theorem inclusion_diagonal_coroot (i j : Fin (m + 1)) (x : ℝˣ) :
    (Pᵥ).inclusion (m + 1) (Iwasawa.diagonalUnits (kpCorootTuple i j x)) =
      kpCorootMatrix i j ((Pᵥ).unitIdele.toMonoidHom x) := by
  rw [(Pᵥ).inclusion_diagonalUnits, kpCorootTuple_map, kpCorootMatrix, MonoidHom.comp_apply]

/-- An absolutely convergent real covered integral retains upper invariance. Its covariance
along an adjacent coroot uses the input root pulled back by the inverse permutation and the
output simple half modulus. In odd parity the two angular endpoint values cancel. -/
def KPRealCoveredCorootCovarianceStatement : Prop :=
  let L := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  let I := kpCoveredLocalIntertwiningIntegral volume L ι
  (primitiveRoots n K).Nonempty → (∀ a : A, a ^ n = 1) →
  (∀ a : W, p (ι a) = (Pᵥ).inclusion (m + 1) (q a)) →
  ∀ (ω : M →* ℂˣ) (ν : Fin (m + 1) → ℂ) (f : E → ℂ),
    IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) f →
    (∀ u g, f (ι (L u) * g) = f g) →
    (∀ (s : Equiv.Perm (Fin (m + 1))) (b : W), q b = (permutation (m + 1) ℝ s)⁻¹ →
      ∀ g, Integrable (kpCoveredLocalIntertwiningIntegrand L ι s b f g)
        (Measure.pi fun _ : InversionRoot s => volume)) →
    ∀ (s : Equiv.Perm (Fin (m + 1))) (b : W), q b = (permutation (m + 1) ℝ s)⁻¹ →
      ∀ (i j : Fin (m + 1)), j.val = i.val + 1 →
        IsKPRootPowerHeckeCharacter D c ω (s.symm i) (s.symm j) χ →
        (∀ u g, I s b f (ι (L u) * g) = I s b f g) ∧
        (∀ (a : ℝ → W), a 0 = 1 → (∀ x y, a (x + y) = a x * a y) →
          (∀ t, q (a t) = realAnglePositiveCoroot i j t) →
          ∀ (t : ℝ) (g : E), I s b f (ι (a t) * g) =
            Complex.exp (((dᵥ).exponent / (n : ℂ) + (ν (s.symm i) - ν (s.symm j)) + 1) *
              (t : ℂ)) * I s b f g) ∧
        (∀ d₀ : W, q d₀ = blockRotation (m + 1) i Real.pi → (dᵥ).parity ≠ 0 →
          ∀ g : E, I s b f g + I s b f (ι d₀ * g) = 0)

/-- An absolutely convergent real covered integral retains upper invariance. Its covariance
along an adjacent coroot uses the input root pulled back by the inverse permutation and the
output simple half modulus. In degree one a half-turn acts by the real Tate sign. -/
def KPRealCoveredCorootCovarianceWithSignStatement : Prop :=
  let L := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  let I := kpCoveredLocalIntertwiningIntegral volume L ι
  (primitiveRoots n K).Nonempty → (∀ a : A, a ^ n = 1) →
  (∀ a : W, p (ι a) = (Pᵥ).inclusion (m + 1) (q a)) →
  ∀ (ω : M →* ℂˣ) (ν : Fin (m + 1) → ℂ) (f : E → ℂ),
    IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) f →
    (∀ u g, f (ι (L u) * g) = f g) →
    (∀ (s : Equiv.Perm (Fin (m + 1))) (b : W), q b = (permutation (m + 1) ℝ s)⁻¹ →
      ∀ g, Integrable (kpCoveredLocalIntertwiningIntegrand L ι s b f g)
        (Measure.pi fun _ : InversionRoot s => volume)) →
    ∀ (s : Equiv.Perm (Fin (m + 1))) (b : W), q b = (permutation (m + 1) ℝ s)⁻¹ →
      ∀ (i j : Fin (m + 1)), j.val = i.val + 1 →
        IsKPRootPowerHeckeCharacter D c ω (s.symm i) (s.symm j) χ →
        (∀ u g, I s b f (ι (L u) * g) = I s b f g) ∧
        (∀ (a : ℝ → W), a 0 = 1 → (∀ x y, a (x + y) = a x * a y) →
          (∀ t, q (a t) = realAnglePositiveCoroot i j t) →
          ∀ (t : ℝ) (g : E), I s b f (ι (a t) * g) =
            Complex.exp (((dᵥ).exponent / (n : ℂ) + (ν (s.symm i) - ν (s.symm j)) + 1) *
              (t : ℂ)) * I s b f g) ∧
        (∀ d₀ : W, q d₀ = blockRotation (m + 1) i Real.pi → n = 1 →
          ∀ g : E, I s b f (ι d₀ * g) = (-1 : ℂ) ^ (dᵥ).parity.val * I s b f g)

set_option maxHeartbeats 1500000 in
theorem kpRealCoveredCorootCovarianceWithSign :
    KPRealCoveredCorootCovarianceWithSignStatement D c hv χ U hn hq hc hk ι := by
  intro hζ hA hι ω ν f hf hU hInt s b hb i j hij hχ
  have hne : i ≠ j := by omega
  let i' := s.symm i
  let j' := s.symm j
  have hne' : i' ≠ j' := s.symm.injective.ne hne
  have hlaw := kpRealCoveredBorelLaw hn hq hc hk ι f hU hInt s b hb
  obtain ⟨hpos, _⟩ := kpRealCorootCovariance hv χ D c U hζ hA hne' hχ
  have hconj (d : W) (x : ℝˣ) (hd : q d = Iwasawa.diagonalUnits (kpCorootTuple i j x)) :
      q (b * d * b⁻¹) = Iwasawa.diagonalUnits (kpCorootTuple i' j' x) := by
    rw [map_mul, map_mul, map_inv, hb, inv_inv, hd, permutation_inv_mul_diagonalUnits_mul,
      corootTuple_comp_perm s hne]
  refine ⟨hlaw.1, ?_, ?_⟩
  · intro a ha hadd hproj t g
    let a' : ℝ → E := fun y => ι (b * a y * b⁻¹)
    have ha' : a' 0 = 1 := by simp [a', ha]
    have hadd' (x y : ℝ) : a' (x + y) = a' x * a' y := by
      dsimp only [a']
      rw [hadd, ← map_mul]
      congr 1
      group
    have hproj' (y : ℝ) : p (a' y) = (Pᵥ).inclusion (m + 1) (realAnglePositiveCoroot i' j' y) := by
      dsimp only [a']
      rw [hι, hconj (a y) (corootExpUnit y) ((hproj y).trans
        (realAnglePositiveCoroot_eq_diagonal hne y)), realAnglePositiveCoroot_eq_diagonal hne']
    have h := hlaw.2 _ (a t) ((hproj t).trans (realAnglePositiveCoroot_eq_diagonal hne t)) _
      (hpos a' ha' hadd' hproj' ν f hf t) g
    let ρ := borelRho (m + 1) i' - borelRho (m + 1) j'
    let J := kpRealInversionJacobian s (kpCorootTuple i j (corootExpUnit t))
    have hjac : (J : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ)) = Complex.exp (t : ℂ) := by
      have hj := inversionJacobian_coroot s hne (corootExpUnit t)
      rw [borelRho_sub_of_succ (m + 1) hij] at hj
      change J * |Real.exp t| ^ ρ = |Real.exp t| ^ (1 : ℝ) at hj
      rw [abs_of_pos (Real.exp_pos t), Real.rpow_one, ← Real.exp_mul, mul_comm t ρ] at hj
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, hj, Complex.ofReal_exp]
    rw [h]
    congr 1
    let z := (dᵥ).exponent / (n : ℂ) + (ν i' - ν j')
    change Complex.exp ((z + (ρ : ℂ)) * (t : ℂ)) * (J : ℂ) =
      Complex.exp ((z + 1) * (t : ℂ))
    rw [add_mul, Complex.exp_add, mul_assoc, mul_comm _ (J : ℂ), hjac, ← Complex.exp_add]
    congr 1
    ring
  · intro d₀ hd₀ hn₁ g
    have hd := hd₀.trans (halfTurn_eq_diagonal hij)
    have hd' : p (ι (b * d₀ * b⁻¹)) = kpCorootMatrix i' j' ((Pᵥ).unitIdele.toMonoidHom (-1)) := by
      rw [hι, hconj d₀ (-1) hd, inclusion_diagonal_coroot hv]
    have hs (y : E) : f (ι (b * d₀ * b⁻¹) * y) = (-1 : ℂ) ^ (dᵥ).parity.val * f y :=
      kpRealLinearCorootCovariance hv χ D c U hn₁ hA hne' hχ _ hd' ν hf y
    have hj : kpRealInversionJacobian s (kpCorootTuple i j (-1 : ℝˣ)) = 1 := by
      simpa using inversionJacobian_coroot s hne (-1 : ℝˣ)
    rw [hlaw.2 _ d₀ hd _ hs g, hj]
    simp

/-- In odd real Tate parity the two half-turn values cancel. -/
theorem kpRealCoveredCorootCovariance :
    KPRealCoveredCorootCovarianceStatement D c hv χ U hn hq hc hk ι := by
  intro hζ hA hι ω ν f hf hU hInt s b hb i j hij hχ
  obtain ⟨hupper, hpos, hsign⟩ :=
    kpRealCoveredCorootCovarianceWithSign D c hv χ U hn hq hc hk ι hζ hA hι
      ω ν f hf hU hInt s b hb i j hij hχ
  refine ⟨hupper, hpos, ?_⟩
  intro d₀ hd₀ hodd g
  rcases eq_one_or_eq_two_of_isReal hζ hv with hn₁ | hn₂
  · have hparity : (dᵥ).parity.val = 1 := by
      have hlt := (dᵥ).parity.isLt
      have hne : (dᵥ).parity.val ≠ 0 := fun h => hodd (Fin.ext h)
      omega
    rw [hsign d₀ hd₀ hn₁ g, hparity]
    simp
  · exact (hodd (kpRealRootParity_eq_zero_of_degree_two hv χ D c hn₂ hA hχ)).elim

end Langlands.KazhdanPatterson
