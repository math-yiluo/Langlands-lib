import Langlands.Covering.KazhdanPatterson.KPRealCoveredSimpleBorelLaw
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningComposition
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer

/-! # The real Borel law for covered intertwining integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.GeneralLinear Langlands.GeneralLinear.PositiveSpherical
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open scoped Classical

universe v w

variable {m : ℕ} {W : Type v} [Group W] {E : Type w} [Group E]
  {q : W →* GeneralLinear (m + 1) ℝ} {n : ℕ}
  (hn : (n : ℝ) ≠ 0) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center W)
  (hk : ∀ z ∈ q.ker, z ^ n = 1) (ι : W →* E)

/-- The factor on the integral from changing real inversion coordinates by diagonal
conjugation. -/
def kpRealInversionJacobian (s : Equiv.Perm (Fin (m + 1)))
    (a : Fin (m + 1) → ℝˣ) : ℝ :=
  ∏ ij : InversionRoot s, |(a ij.val.1 : ℝ)⁻¹ * (a ij.val.2 : ℝ)|⁻¹

theorem kpRealInversionJacobian_mul {s t : Equiv.Perm (Fin (m + 1))}
    (h : permutationInversionCount (m + 1) (s * t) =
      permutationInversionCount (m + 1) s + permutationInversionCount (m + 1) t)
    (a : Fin (m + 1) → ℝˣ) :
    kpRealInversionJacobian (s * t) a =
      kpRealInversionJacobian t (a ∘ s) * kpRealInversionJacobian s a := by
  unfold kpRealInversionJacobian
  rw [← (inversionRootSumEquiv h).symm.prod_comp, Fintype.prod_sum_type]
  simp only [Function.comp_apply, inversionRootSumEquiv_symm_inl, inversionRootSumEquiv_symm_inr]

theorem kpRealInversionJacobian_simpleReflection {i j : Fin (m + 1)}
    (hij : i.val + 1 = j.val) (a : Fin (m + 1) → ℝˣ) :
    kpRealInversionJacobian (simpleReflection i j) a = |(a i : ℝ)⁻¹ * (a j : ℝ)|⁻¹ := by
  let := simpleRootUnique hij
  exact Fintype.prod_unique _

private theorem not_isInversionRoot_one (i j : Fin (m + 1)) :
    ¬ IsInversionRoot (1 : Equiv.Perm (Fin (m + 1))) (i, j) := by
  rintro ⟨hij, hji⟩
  simp only [inv_one, Equiv.Perm.coe_one, id_eq] at hji
  exact lt_asymm hij hji

private instance : IsEmpty (InversionRoot (1 : Equiv.Perm (Fin (m + 1)))) :=
  ⟨fun p => not_isInversionRoot_one p.val.1 p.val.2 p.2⟩

@[simp] theorem kpRealInversionJacobian_one (a : Fin (m + 1) → ℝˣ) :
    kpRealInversionJacobian 1 a = 1 :=
  Fintype.prod_empty _

/-- The integral for the identity permutation evaluates the section at the point
translated by the lift. -/
theorem kpCoveredLocalIntertwiningIntegral_one
    (L : upperUnipotent (m + 1) ℝ →* W) (b : W) (f : E → ℂ) (g : E) :
    kpCoveredLocalIntertwiningIntegral volume L ι 1 b f g = f (ι b * g) := by
  have hcoord (x : InversionRoot (1 : Equiv.Perm (Fin (m + 1))) → ℝ) :
      ((inversionCoordinates (F := ℝ) (1 : Equiv.Perm (Fin (m + 1)))).symm x).val = 1 := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [inversionCoordinates_symm_entry, Units.val_one, Matrix.one_apply]
    simp [not_isInversionRoot_one]
  have he (x : InversionRoot (1 : Equiv.Perm (Fin (m + 1))) → ℝ) :
      kpCoveredLocalIntertwiningIntegrand L ι 1 b f g x = f (ι b * g) := by
    dsimp only [kpCoveredLocalIntertwiningIntegrand]
    rw [show (⟨_, inversionUnipotent_le_upperUnipotent _
        ((inversionCoordinates (F := ℝ) (1 : Equiv.Perm (Fin (m + 1)))).symm x).property⟩ :
        upperUnipotent (m + 1) ℝ) = 1 from Subtype.ext (hcoord x), map_one, mul_one]
  simp only [kpCoveredLocalIntertwiningIntegral, he]
  rw [Measure.pi_of_empty, integral_const]
  simp

/-- When all the local inversion-coordinate integrals converge absolutely, each integral
preserves upper invariance and transports a diagonal eigenvalue with the inversion Jacobian. -/
def KPRealCoveredBorelLawStatement : Prop :=
  let L := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  let I := kpCoveredLocalIntertwiningIntegral volume L ι
  ∀ (f : E → ℂ), (∀ u g, f (ι (L u) * g) = f g) →
    (∀ (s : Equiv.Perm (Fin (m + 1))) (b : W), q b = (permutation (m + 1) ℝ s)⁻¹ →
      ∀ g, Integrable (kpCoveredLocalIntertwiningIntegrand L ι s b f g)
        (Measure.pi fun _ : InversionRoot s => volume)) →
    ∀ (s : Equiv.Perm (Fin (m + 1))) (b : W), q b = (permutation (m + 1) ℝ s)⁻¹ →
      (∀ u g, I s b f (ι (L u) * g) = I s b f g) ∧
      ∀ (a : Fin (m + 1) → ℝˣ) (d : W), q d = Iwasawa.diagonalUnits a →
        ∀ B : ℂ, (∀ g, f (ι (b * d * b⁻¹) * g) = B * f g) →
          ∀ g, I s b f (ι d * g) = B * (kpRealInversionJacobian s a : ℂ) * I s b f g

theorem kpRealCoveredBorelLaw : KPRealCoveredBorelLawStatement hn hq hc hk ι := by
  intro f hU hInt s
  let L := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  let I := kpCoveredLocalIntertwiningIntegral volume L ι
  suffices h : ∀ l (s : Equiv.Perm (Fin (m + 1))), permutationInversionCount (m + 1) s = l →
      ∀ (b : W), q b = (permutation (m + 1) ℝ s)⁻¹ →
        (∀ u g, I s b f (ι (L u) * g) = I s b f g) ∧
        ∀ (a : Fin (m + 1) → ℝˣ) (d : W), q d = Iwasawa.diagonalUnits a →
          ∀ B : ℂ, (∀ g, f (ι (b * d * b⁻¹) * g) = B * f g) →
            ∀ g, I s b f (ι d * g) = B * (kpRealInversionJacobian s a : ℂ) * I s b f g
    from h _ s rfl
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro s hs b hb
  by_cases h1 : s = 1
  · subst s
    have hb0 : b ∈ q.ker := by simpa using hb
    have hbcent := Subgroup.mem_center_iff.mp (hc hb0)
    constructor
    · intro u g
      simp only [I, kpCoveredLocalIntertwiningIntegral_one]
      rw [← mul_assoc, ← map_mul, ← hbcent (L u), map_mul, mul_assoc, hU]
    · intro a d _ B hB g
      simp only [I, kpCoveredLocalIntertwiningIntegral_one, kpRealInversionJacobian_one,
        Complex.ofReal_one, mul_one]
      have he : ι b * (ι d * g) = ι (b * d * b⁻¹) * (ι b * g) := by
        simp only [map_mul, map_inv]
        group
      rw [he, hB]
  obtain ⟨i, j, hij, t, rfl, hlt, hlen⟩ := exists_simpleReflection_mul h1
  let τ := simpleReflection i j
  change permutationInversionCount (m + 1) (τ * t) = l at hs
  have ht : permutationInversionCount (m + 1) t < l := hs ▸ hlt
  obtain ⟨b₁, hb₁⟩ := hq ((permutation (m + 1) ℝ τ)⁻¹)
  let b₂ := b * b₁⁻¹
  have hb₂ : q b₂ = (permutation (m + 1) ℝ t)⁻¹ := by
    change q (b * b₁⁻¹) = _
    rw [map_mul, map_inv, hb, hb₁, inv_inv]
    change ((permutation (m + 1) ℝ (τ * t)) : GeneralLinear (m + 1) ℝ)⁻¹ * _ = _
    rw [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hbprod : b₂ * b₁ = b := by simp [b₂, mul_assoc]
  let G := I t b₂ f
  have hG := ih _ ht t rfl b₂ hb₂
  have hsimple := kpRealCoveredSimpleBorelLaw hn hq hc hk ι hij.symm b₁ hb₁ G hG.1
  have hcomp (g : E) : I (τ * t) b f g = I τ b₁ G g := by
    have hint := hInt (τ * t) b hb g
    rw [← hbprod] at hint ⊢
    exact kpCoveredLocalIntertwiningComposition hn hq hc hk volume ι τ t hlen b₁ b₂ hb₁ hb₂
      f g hint
  constructor
  · intro u g
    change I (τ * t) b f (ι (L u) * g) = I (τ * t) b f g
    rw [hcomp, hcomp]
    exact hsimple.1 u g
  intro a d hd B hB g
  change I (τ * t) b f (ι d * g) = B * (kpRealInversionJacobian (τ * t) a : ℂ) * I (τ * t) b f g
  let d₁ := b₁ * d * b₁⁻¹
  have hd₁ : q d₁ = Iwasawa.diagonalUnits (a ∘ τ) := by
    change q (b₁ * d * b₁⁻¹) = _
    rw [map_mul, map_mul, map_inv, hb₁, inv_inv, hd, permutation_inv_mul_diagonalUnits_mul]
  have hB₁ (y : E) : f (ι (b₂ * d₁ * b₂⁻¹) * y) = B * f y := by
    have he : b₂ * d₁ * b₂⁻¹ = b * d * b⁻¹ := by
      rw [← hbprod]
      dsimp only [d₁]
      group
    rw [he, hB]
  have hjac := kpRealInversionJacobian_mul (s := τ) (t := t) hlen a
  have hjac₁ : kpRealInversionJacobian τ a = |(a i : ℝ)⁻¹ * (a j : ℝ)|⁻¹ :=
    kpRealInversionJacobian_simpleReflection hij.symm a
  rw [hcomp, hcomp, hjac, hjac₁, Complex.ofReal_mul, ← mul_assoc]
  have hstep := hsimple.2 a d hd _ (hG.2 (a ∘ τ) d₁ hd₁ B hB₁) g
  exact hstep

end Langlands.KazhdanPatterson
