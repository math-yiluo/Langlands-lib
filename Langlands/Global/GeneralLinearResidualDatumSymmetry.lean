import Langlands.Global.GeneralLinearResidualDatumPoleDefect
import Langlands.Global.GeneralLinearResidualSymmetricWallZeros

/-! # Symmetrization at a repeated labelled exponent -/
noncomputable section
open Set Filter
open scoped Topology Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.Global.GeneralLinearResidual
variable {α : Type*} {b : ℕ} {L : Fin b → α} {s : Fin b → ℂ}
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

/-- Permutations fixing the label and the exponent in every position. -/
def datumStabilizer (L : Fin b → α) (s : Z) : Subgroup W where
  carrier := {e | ∀ i, L (e i) = L i ∧ s (e i) = s i}
  one_mem' := fun _ => ⟨rfl,rfl⟩
  mul_mem' := fun {e f} he hf i => ⟨((he (f i)).1.trans (hf i).1), ((he (f i)).2.trans (hf i).2)⟩
  inv_mem' := fun {e} he i => by
    have h := he (e.symm i)
    rw [Equiv.apply_symm_apply] at h
    exact ⟨h.1.symm,h.2.symm⟩

/-- Sum over the simultaneous stabilizer, without dividing by its order. -/
def datumOrbitSum (L : Fin b → α) (s : Z) (f : Z → ℂ) (z : Z) : ℂ :=
  ∑ e : datumStabilizer L s, f (z ∘ e.val)

theorem datumStabilizer_swap {i j : Fin b} (hL : L i = L j) (hs : s i = s j) :
    Equiv.swap i j ∈ datumStabilizer L s :=
  fun k => ⟨Equiv.apply_swap_eq_self hL k, Equiv.apply_swap_eq_self hs k⟩

theorem datumOrbitSum_comp (f : Z → ℂ) (z : Z) (e : datumStabilizer L s) :
    datumOrbitSum L s f (z ∘ e.val) = datumOrbitSum L s f z :=
  Equiv.sum_comp (Equiv.mulLeft e) (fun k : datumStabilizer L s => f (z ∘ k.val))

theorem datumOrbitSum_local_bound {f : Z → ℂ} {U : Set Z} (hU : IsOpen U) (hs : s ∈ U)
    (hf : DifferentiableOn ℂ f U)
    (hv : ∀ p ∈ matchedEqualPairs L s, ∀ z ∈ U, z p.1 = z p.2 → f z = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 s,
      ‖datumOrbitSum L s f z‖ ≤ M * ‖z - s‖ ^ (2 * (matchedEqualPairs L s).card) := by
  let V := ⋂ e : datumStabilizer L s, (fun z : Z => z ∘ e.val) ⁻¹' U
  have ho : IsOpen V := isOpen_iInter_of_finite fun e =>
    hU.preimage (continuous_pi fun _ => continuous_apply _)
  have hsV : s ∈ V := mem_iInter.mpr fun e => by
    change s ∘ e.val ∈ U
    rwa [show s ∘ e.val = s from funext fun i => (e.property i).2]
  have hd : DifferentiableOn ℂ (datumOrbitSum L s f) V := by
    apply DifferentiableOn.fun_sum
    intro e _
    have h : Differentiable ℂ (fun z : Z => z ∘ e.val) := differentiable_pi.mpr fun i =>
      differentiable_apply (e.val i)
    exact hf.comp h.differentiableOn (fun _ h => mem_iInter.mp h e)
  have hsym : HasSymmetricWallZeros (matchedEqualPairs L s) (datumOrbitSum L s f) V := by
    refine ⟨fun p hp h => (mem_matchedEqualPairs.mp hp).1.not_ge
      (mem_matchedEqualPairs.mp h).1.le, fun p hp z hz => ?_⟩
    obtain ⟨hlt,hL,he⟩ := mem_matchedEqualPairs.mp hp
    refine ⟨fun heq => ?_, datumOrbitSum_comp f z ⟨_, datumStabilizer_swap hL he⟩⟩
    refine Finset.sum_eq_zero fun e _ => ?_
    let i := e.val.symm p.1
    let j := e.val.symm p.2
    have hi : e.val i = p.1 := e.val.apply_symm_apply _
    have hj : e.val j = p.2 := e.val.apply_symm_apply _
    have hne : i ≠ j := fun h => hlt.ne (hi.symm.trans ((congrArg e.val h).trans hj))
    have hl : L i = L j := by rw [← (e.property i).1, ← (e.property j).1, hi, hj, hL]
    have hh : s i = s j := by rw [← (e.property i).2, ← (e.property j).2, hi, hj, he]
    have hz' : (z ∘ e.val) i = (z ∘ e.val) j := by simp only [Function.comp_apply, hi, hj, heq]
    rcases hne.lt_or_gt with h | h
    · exact hv (i,j) (mem_matchedEqualPairs.mpr ⟨h,hl,hh⟩) _ (mem_iInter.mp hz e) hz'
    · exact hv (j,i) (mem_matchedEqualPairs.mpr ⟨h,hl.symm,hh.symm⟩) _ (mem_iInter.mp hz e) hz'.symm
  exact hsym.local_bound ho hd hsV fun _ hp => (mem_matchedEqualPairs.mp hp).2.2

theorem matchedUnitProduct_comp (hr : Antitone fun i => (s i).re) (e : datumStabilizer L s) (z : Z) :
    coordinateDifferenceProduct (matchedUnitPairs L s) 1 (z ∘ e.val) =
      coordinateDifferenceProduct (matchedUnitPairs L s) 1 z := by
  have he (i j) : (i,j) ∈ matchedUnitPairs L s ↔ L i = L j ∧ s i - s j = 1 := by
    rw [mem_matchedUnitPairs]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    by_contra! hle
    have hh := congrArg Complex.re h.2
    rw [Complex.sub_re, Complex.one_re] at hh
    linarith [show (s i).re ≤ (s j).re from hr hle]
  refine Finset.prod_equiv (Equiv.prodCongr e.val e.val) ?_ (fun _ _ => rfl)
  rintro ⟨i,j⟩
  change (i,j) ∈ matchedUnitPairs L s ↔ (e.val i,e.val j) ∈ matchedUnitPairs L s
  simp only [he, (e.property i).1, (e.property j).1,
    (e.property i).2, (e.property j).2]

theorem heightConcentration_comp (f : ℂ → ℂ) (T K : ℝ) (z : Z) (e : W) (he : s ∘ e = s) :
    heightConcentration f s T K (z ∘ e) = heightConcentration f s T K z := by
  have h (i) : s (e i) = s i := congrFun he i
  unfold heightConcentration
  rw [← Equiv.sum_comp e (fun i => (T * (z i - s i)) * (s i).re),
    ← Equiv.prod_comp e (fun i => f (T * (z i - s i)))]
  simp only [Function.comp_apply, h]

theorem heightConcentration_reflected (f : ℂ → ℂ) (T K : ℝ) (z : Z) {τ ρ : W}
    (hτ : reflectedHeight s ∘ τ = s) (hρ : reflectedHeight s ∘ ρ = s) :
    heightConcentration f s T K (reflectedHeight z ∘ τ) =
      heightConcentration f s T K (reflectedHeight z ∘ ρ) := by
  let e := τ.trans ρ.symm
  have h (x : Z) : (x ∘ ρ) ∘ e = x ∘ τ := by funext i; simp [e]
  rw [← h (reflectedHeight z)]
  exact heightConcentration_comp _ _ _ _ _ (by rw [← hρ, h, hτ, hρ])

end Langlands.Global.GeneralLinearResidual
