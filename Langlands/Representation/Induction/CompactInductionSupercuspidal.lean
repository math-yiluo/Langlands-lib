import Langlands.AllField.Representation.GodementJacquet.SupercuspidalCoefficientTests
import Langlands.Representation.CuspidalSupport.HarishChandraBoundaryProof

/-! # Supercuspidality from compactly supported determinant-unit coefficients -/

noncomputable section

namespace Langlands.GeneralLinear

universe uF uV

/-- On the positive one-block Levi, the Levi embedding is evaluation at the single block. -/
private theorem oneBlock_leviEmbedding_eval {F : Type uF} [Field F] {n : ℕ} (hn : 0 < n)
    (m : (CuspidalSupport.LeviAdmissibility.oneBlock n hn).Levi F) :
    (CuspidalSupport.LeviAdmissibility.oneBlock n hn).leviEmbedding F m =
      m ⟨0, Nat.zero_lt_one⟩ := by
  let B := CuspidalSupport.LeviAdmissibility.oneBlock n hn
  have hB : B.length = 1 := rfl
  let b : Fin B.length := ⟨0, Nat.zero_lt_one⟩
  apply Units.ext
  ext i j
  have hi : B.index b i = i := Fin.ext (B.singleBlock_index_val hB b i)
  have hj : B.index b j = j := Fin.ext (B.singleBlock_index_val hB b j)
  have h := B.leviEmbedding_apply_same F m b i j
  rw [hi, hj] at h
  exact h

/-- **Harish-Chandra's criterion, converse direction, for `GL_n`.** An admissible
representation of `GL_n(F)`, `n > 0`, whose coefficients against smooth dual vectors all
have compact support on the subgroup `|det g| = 1`, is supercuspidal. -/
theorem isSupercuspidal_of_compactDeterminantUnitCoefficients {F : Type uF} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 0 < n)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F) V)
    (hρ : IsAdmissible ρ)
    (hc : ∀ (v : V) (ℓ : Module.Dual ℂ V), IsSmoothVector ρ.dual ℓ →
      HasCompactSupport (fun g : ((LocalFieldData.ofInstances F).determinantNorm n).ker =>
        ℓ (ρ g.val v))) :
    IsSupercuspidal ρ := by
  let T := LocalFieldData.ofInstances F
  let B := CuspidalSupport.LeviAdmissibility.oneBlock n hn
  let ρB : Representation ℂ (B.Levi F) V := ρ.comp (B.leviEmbedding F)
  have hadm : IsAdmissible ρB := by
    exact (isAdmissible_comp_continuousMulEquiv_iff ρ
      (B.singleBlockLeviEquivContinuous rfl F)).2 hρ
  have hcB : HasCompactSmoothDualCoefficients
      (AllField.CuspidalSupport.determinantUnitRestriction T B ρB) := by
    intro v ℓ hℓ
    have hℓB : IsSmoothVector ρB.dual ℓ := by
      rw [AllField.CuspidalSupport.determinantUnitRestriction, dual_comp_monoidHom] at hℓ
      exact (isSmoothVector_restrict_open_iff ρB.dual
        (AllField.CuspidalSupport.determinantUnitOpenSubgroup T B) ℓ).1 hℓ
    have hℓ' : IsSmoothVector ρ.dual ℓ :=
      (isSmoothVector_dual_comp_continuousMulEquiv_iff ρ
        (B.singleBlockLeviEquivContinuous rfl F) ℓ).1 hℓB
    have h := (hc v ℓ hℓ').comp_homeomorph
      (AllField.GodementJacquet.oneBlockDeterminantUnitHomeomorph T hn).symm
    convert h using 1
    · rfl
    funext g
    change ℓ (ρ (B.leviEmbedding F g.val) v) = ℓ (ρ (g.val ⟨0, Nat.zero_lt_one⟩) v)
    rw [oneBlock_leviEmbedding_eval hn]
  have hq := AllField.CuspidalSupport.leviHarishChandraConverseTheorem F T n B
    (SmoothRep.of ρB hadm.1) hcB
  exact (AllField.CuspidalSupport.singleBlockCuspidalityClause T n B rfl V ρ).mp ⟨hadm, hq⟩

end Langlands.GeneralLinear
