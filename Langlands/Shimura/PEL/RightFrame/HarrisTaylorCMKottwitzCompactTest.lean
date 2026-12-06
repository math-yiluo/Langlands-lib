import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzQuotientTest
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Analysis.DixmierMalliavin.Product

/-! # Compactly supported tests on the Harris quotient -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical CompactlySupported

namespace Langlands.Shimura.KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The arithmetic mean of tests with the same positive central character. -/
def averageTestFunction {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ} {m : ℕ}
    (f : Fin m → TestFunction σ χ) : TestFunction σ χ where
  toFun g := (m : ℂ)⁻¹ * ∑ i, (f i).toFun g
  smooth := by
    rw [show (fun g : σ.Points ℝ => (m : ℂ)⁻¹ * ∑ i, (f i).toFun g) =
        (m : ℂ)⁻¹ • ∑ i, (f i).toFun by
      funext g
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]]
    apply AlgebraInvolution.IsSmoothReal.const_smul
    suffices h : ∀ s : Finset (Fin m), σ.IsSmoothReal (∑ i ∈ s, (f i).toFun) from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        change σ.IsSmoothReal (fun _ => 0)
        exact σ.isSmoothReal_const 0
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact (f i).smooth.add ih
  compact := by
    have h : HasCompactSupport (∑ i : Fin m, fun g : normOne σ => (f i).toFun g) :=
      HasCompactSupport.finset_sum (fun i _ => (f i).compact)
    rw [show (fun g : normOne σ => (m : ℂ)⁻¹ * ∑ i, (f i).toFun g) =
        (fun _ => (m : ℂ)⁻¹) * ∑ i, (fun g : normOne σ => (f i).toFun g) by
      funext g
      simp only [Pi.mul_apply, Finset.sum_apply]]
    exact h.mul_left
  equivariant r g := by
    simp only [TestFunction.equivariant, ← Finset.mul_sum, mul_left_comm (↑m : ℂ)⁻¹]

end Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal Langlands.Analysis.DixmierMalliavin

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  [Module.Finite ℚ A]

set_option hygiene false in
local notation "Gf" => σ.FiniteAdelicPoints

variable (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) (J : Subgroup Gf)

omit [Module.Finite ℚ A] in
/-- The finite scale character is trivial at a compact level. -/
theorem finiteScaleCharacter_eq_one_of_mem_compact (hJ : IsCompact (J : Set Gf)) {g : Gf}
    (hg : g ∈ J) : finiteScaleCharacter σ χ g = 1 := by
  change χ (scalarCentral σ (finiteScale σ g).val) = 1
  rw [finiteScale_eq_one_of_mem_compact σ J hJ hg, OneMemClass.coe_one]
  have h : scalarCentral σ 1 = 1 := Subtype.ext (map_one (scalarPoint σ))
  rw [h, map_one]

variable {R : Type*} [CommRing R] (ι : R →+* ℂ)

/-- A finite test on left cosets, multiplied by the character of the finite scale. The result is
invariant under right multiplication by the level. -/
def compactFiniteTest (hJo : IsOpen (J : Set Gf)) (hJc : IsCompact (J : Set Gf))
    (w : Gf ⧸ J →₀ R) : C_c(Gf, ℂ) := by
  let c (q : Gf ⧸ J) : ℂ := (finiteScaleCharacter σ χ q.out : ℂ) * ι (w q)
  refine ⟨⟨w.support.sum (fun q : Gf ⧸ J => (fun _ => c q) * cosetIndicator J q.out), ?_⟩, ?_⟩
  · rw [show (w.support.sum (fun q : Gf ⧸ J => (fun _ => c q) * cosetIndicator J q.out)) =
        (fun g => ∑ q ∈ w.support, c q * cosetIndicator J q.out g) by
      funext g
      simp only [Finset.sum_apply, Pi.mul_apply]]
    exact continuous_finsetSum w.support (fun q _ => continuous_const.mul
      (continuous_cosetIndicator J hJo (Quotient.out q)))
  · exact HasCompactSupport.finset_sum (fun (q : Gf ⧸ J) _ =>
      (hasCompactSupport_cosetIndicator J hJc q.out).mul_left)

@[simp] theorem compactFiniteTest_apply (hJo : IsOpen (J : Set Gf))
    (hJc : IsCompact (J : Set Gf)) (w : Gf ⧸ J →₀ R) (g : Gf) :
    compactFiniteTest σ χ J ι hJo hJc w g = (finiteScaleCharacter σ χ g : ℂ) * ι (w g) := by
  let q : Gf ⧸ J := g
  change (w.support.sum (fun j : Gf ⧸ J => (fun _ : Gf =>
    (finiteScaleCharacter σ χ j.out : ℂ) * ι (w j)) * cosetIndicator J j.out)) g =
      (finiteScaleCharacter σ χ g : ℂ) * ι (w q)
  simp only [Finset.sum_apply, Pi.mul_apply]
  have he (j : Gf ⧸ J) : j.out⁻¹ * g ∈ J ↔ j = q := by
    rw [← QuotientGroup.eq]
    change ⟦j.out⟧ = q ↔ j = q
    rw [Quotient.out_eq]
  have hχ : finiteScaleCharacter σ χ q.out = finiteScaleCharacter σ χ g := by
    conv_rhs => rw [← mul_inv_cancel_left q.out g, map_mul,
      finiteScaleCharacter_eq_one_of_mem_compact σ χ J hJc ((he q).2 rfl), mul_one]
  rw [Finset.sum_eq_single q]
  · rw [cosetIndicator_apply, ite_eq_left ((he q).2 rfl), mul_one, hχ]
  · intro j _ hj
    rw [cosetIndicator_apply, ite_eq_right (mt (he j).1 hj), mul_zero]
  · intro hq
    have hzero : w q = 0 := Finsupp.notMem_support_iff.mp hq
    rw [hzero, map_zero, mul_zero, zero_mul]

/-- The product of the real restriction and the corrected finite test is continuous and
compactly supported on the quotient. -/
def compactQuotientTest (hJo : IsOpen (J : Set Gf)) (hJc : IsCompact (J : Set Gf))
    (f : TestFunction σ χ) (w : Gf ⧸ J →₀ R) : C_c(QuotientPoints σ, ℂ) := by
  let v := compactFiniteTest σ χ J ι hJo hJc w
  refine ⟨⟨fun g => f.toFun g.1.val * v g.2, ?_⟩, ?_⟩
  · exact ((continuous_of_isSmoothReal σ f.smooth).comp
      (continuous_subtype_val.comp continuous_fst)).mul (v.continuous.comp continuous_snd)
  · change HasCompactSupport (fun g : normOne σ × Gf => f.toFun g.1.val * v g.2)
    refine HasCompactSupport.of_support_subset_isCompact (f.compact.prod v.hasCompactSupport) ?_
    intro g hg
    exact ⟨subset_tsupport _ (fun h => hg (by simp [h])),
      subset_tsupport _ (fun h => hg (by simp [h]))⟩

@[simp] theorem compactQuotientTest_apply (hJo : IsOpen (J : Set Gf))
    (hJc : IsCompact (J : Set Gf)) (f : TestFunction σ χ) (w : Gf ⧸ J →₀ R)
    (g : QuotientPoints σ) : compactQuotientTest σ χ J ι hJo hJc f w g =
      f.toFun g.1.val * ((finiteScaleCharacter σ χ g.2 : ℂ) * ι (w g.2)) := by
  change f.toFun g.1.val * compactFiniteTest σ χ J ι hJo hJc w g.2 = _
  rw [compactFiniteTest_apply]

/-- The compactly supported test agrees with the prescribed test on rational orbits. -/
theorem compactQuotientTest_eq_orbitTest (hJo : IsOpen (J : Set Gf))
    (hJc : IsCompact (J : Set Gf)) (f : TestFunction σ χ) (w : Gf ⧸ J →₀ R)
    (γ : σ.similitudes) (g : QuotientPoints σ) :
    let x := g⁻¹ * rationalPoint σ γ * g
    compactQuotientTest σ χ J ι hJo hJc f w x =
      orbitTest σ f.toFun (fun y => ι (w y)) γ x := by
  intro x
  rw [compactQuotientTest_apply]
  exact (orbitTest_eq_of_splitCentre σ χ f.toFun f.equivariant (fun y => ι (w y)) γ g).symm

end Langlands.Shimura.KottwitzGlobal
