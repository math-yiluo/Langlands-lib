import Langlands.Shimura.Unitary.HarrisBallTrivialization
import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

/-! # Connectedness of the Harris multiplier-one matrix group -/

noncomputable section

open NormedSpace Matrix Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open scoped Matrix.Norms.L2Operator in
private theorem exists_skew_exp_eq_of_commute {n : ℕ} (u J : Matrix (Fin n) (Fin n) ℂ)
    (hu : u ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (hJ : star J = J) (h : Commute u J) :
    ∃ Y : Matrix (Fin n) (Fin n) ℂ, star Y = -Y ∧ Commute Y J ∧ exp Y = u := by
  have hn : IsStarNormal u := isStarNormal_of_mem_unitary hu
  have hfin : (spectrum ℂ u).Finite := Matrix.finite_spectrum u
  let f (z : ℂ) : ℂ := Complex.I * (Complex.arg z : ℂ)
  have huJ : Commute u (star J) := by rw [hJ]; exact h
  have hstar : Commute (star u) J := huJ.star_left
  refine ⟨cfc f u, ?_, h.cfc hstar f, ?_⟩
  · rw [← cfc_star, ← cfc_neg]
    exact cfc_congr fun z _ => by simp [f, Complex.conj_ofReal]
  · have hf : ContinuousOn f (spectrum ℂ u) := hfin.continuousOn _
    have he : ContinuousOn (exp : ℂ → ℂ) (f '' spectrum ℂ u) := exp_continuous.continuousOn
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp' _ _ u he hf]
    conv_rhs => rw [← cfc_id' ℂ u]
    refine cfc_congr fun z hz => ?_
    have hz1 := spectrum.norm_eq_one_of_unitary hu hz
    simpa [f, ← Complex.exp_eq_exp_ℂ, mul_comm Complex.I, hz1] using
      Complex.norm_mul_exp_arg_mul_I z

open scoped Matrix.Norms.Operator

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "N" => (r + 1)
local notation "A" => Matrix (Fin N) (Fin N) ℂ
local notation "M" => (I → A)
local notation "S" => HarrisUnitaryLieModel N I d
local notation "G" => HarrisUnitaryGroup N I d
local notation "K" => harrisUnitaryCompact N I d
local notation "v" => harrisUnitaryMatrix (n := N) (I := I) (d := d)
local notation "J" => harrisSignature (n := N) (d := d)

omit [Fintype I] in
private theorem compact_component_commutes (k : K) (j : I) : Commute (v k.val j) (J j) := by
  by_cases hj : j = d
  · subst j
    change v k.val d * J d = J d * v k.val d
    simpa only [harrisSignature, ite_true, Nat.add_sub_cancel] using
      (mem_harrisUnitaryCompact_iff_commute.mp k.property)
  · simpa only [harrisSignature, ite_eq_right hj, signatureMatrix_self] using
      (Commute.one_right (v k.val j))

private theorem compact_in_exp_range (k : K) : ∃ Y : S, harrisUnitaryExp N I d Y = k.val := by
  have h (j : I) := (mem_harrisUnitaryCompact_iff k.val).mp k.property j
  have hu (j : I) : v k.val j ∈ unitary A :=
    (isUnit_harrisUnitaryComponent k.val j).mem_unitary_iff_mul_star_self.mpr (h j)
  have he (j : I) := exists_skew_exp_eq_of_commute (v k.val j) (J j) (hu j)
    (star_harrisSignature j) (compact_component_commutes k j)
  choose Y hY hcomm hExp using he
  have hS : Y ∈ (S : Submodule ℝ M) := by
    apply mem_harrisUnitaryLieModel_iff.mpr
    funext j
    rw [harrisArchimedeanInvolution_apply_apply]
    change J j * star (Y j) * J j = -(Y j)
    rw [hY, mul_neg, neg_mul, neg_inj,
      ← (hcomm j).eq, mul_assoc, harrisSignature_sq, mul_one]
  refine ⟨⟨Y, hS⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  change exp Y = v k.val
  funext j
  exact (@Pi.coe_exp I (fun _ : I => A) _ _ _
    (fun _ => FiniteDimensional.complete ℂ A) Y j).trans (hExp j)

/-- The multiplier-one matrix group with one negative line is connected. -/
def HarrisUnitaryConnectednessStatement : Prop :=
  have := ‹Fintype I›; ConnectedSpace G

theorem harrisUnitaryConnectedness : HarrisUnitaryConnectednessStatement (r := r) (I := I) (d := d) := by
  let B := HarrisNegativeBall r
  let : ConnectedSpace B := Subtype.connectedSpace ((convex_harrisNegativeBallSet r).isConnected
    ⟨(harrisBallOrigin r).val, (harrisBallOrigin r).property⟩)
  let : ConnectedSpace S := Subtype.connectedSpace ((S : Submodule ℝ M).convex.isConnected
    ⟨0, Submodule.zero_mem _⟩)
  let Φ (p : B × S) : G := harrisBallSection I d p.1 * harrisUnitaryExp N I d p.2
  have hexp : Continuous (harrisUnitaryExp N I d) :=
    (Langlands.LinearLieGroup.isExpLieAlgebra_of_isClosed G
      (isClosed_harrisUnitaryGroup N I d)).continuous_expG
  apply Function.Surjective.connectedSpace (f := Φ) _
    ((continuous_harrisBallSection.comp continuous_fst).mul (hexp.comp continuous_snd))
  intro g
  obtain ⟨⟨z, k⟩, hk⟩ := (harrisBallTrivialization (r := r) I d).surjective g
  obtain ⟨Y, hY⟩ := compact_in_exp_range k
  exact ⟨(z, Y), by simpa only [Φ, hY, harrisBallTrivialization_apply] using hk⟩

end Langlands.Shimura
