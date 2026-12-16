import Langlands.Representation.Archimedean.RealInterlacedMirror
import Langlands.Representation.Archimedean.RealSwapLandingInStages
import Langlands.Representation.Archimedean.RealBlockPositionData

/-! # Transporting the second discrete Fourier condition to the middle pair -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix.Norms.Operator
namespace Langlands.NormalizedIntertwining.Archimedean.Wall
open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealJacquetFrobenius RealBlockJacquet RealBlockMultiplier RealBlockRotation
  RealBlockFourierFinite RealBlockDerivative RealCharacterCrossing RealBlockFlatJacquet
  RealInterlacedJacquet RealBlockPosition GramFormula
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev pair (d e : ComplexCharacterData) : List RealBlock := [.induced d,.induced e]

/-- Jacquet data on a rank-four standard module arising from a single rotation. -/
def RotationData (ds : List RealBlock) (b : ℕ) (μ : ℤ → ℂ) (a : Fin 4 → ℂ)
    (ε : Fin 4 → Fin 2) : Prop :=
  IsRealJacquetFunctional 4 (realStandardRep 4 ds) (realStandardLie 4 ds)
    (blockJacquet 4 ds b μ) a ε

private theorem keep_second {d e : ComplexCharacterData} {a : Fin 4 → ℂ} {ε : Fin 4 → Fin 2}
    {μ : ℤ → ℂ} (h : RotationData (pair d e) 0 μ a ε)
    (ht : expo a 2 = e.exponent + e.weight.natAbs/2)
    (hb : expo a 3 = e.exponent - e.weight.natAbs/2)
    (h2 : (ε 2).val = (e.weight.natAbs+1)%2) (h3 : (ε 3).val = 0)
    (v : KF 4 (pair d e)) :
    ((frobMap h v).val) ∈ KF 4 [.character (charData (ε 0) (expo a 0)),
      .character (charData (ε 1) (expo a 1)),.induced e] := by
  let es := [RealBlock.character (charData (ε 0) (expo a 0)),
    .character (charData (ε 1) (expo a 1)),.induced e]
  have hpos (i : Fin 4) : realPositionCharacter es i = realPositionCharacter (PL (expo a) ε) i := by
    funext x
    rw [PL_position,realPositionCharacter_eq_charFun]
    fin_cases i
    · rfl
    · rfl
    · change charFun ⟨(e.weight.natAbs+1)%2,_⟩ (e.exponent + e.weight.natAbs/2) x =
        charFun (ε 2) (expo a 2) x
      rw [ht,show ε 2 = ⟨(e.weight.natAbs+1)%2,Nat.mod_lt _ two_pos⟩ from Fin.ext h2]
    · change charFun 0 (e.exponent - e.weight.natAbs/2) x = charFun (ε 3) (expo a 3) x
      rw [hb,show ε 3 = 0 from Fin.ext h3]
  have hp : (frobMap h v).val ∈ principalSeries ℝ 4 (realPositionCharacter es) := by
    rw [RealBlockPosition.principalSeries_congr hpos]
    exact (frobMap h v).2.1.1
  refine ⟨RealBlockPosition.mem_realStandardModule_of_unitaryCompact (ds := es) rfl hp ?_,
    (frobMap h v).2.2⟩
  intro p x hx j hj g hg
  rcases p with _ | _ | _ | _ | p <;> simp [es,realInducedBlockAt] at hx
  subst x
  exact blockFourierCoefficient_frobFun_eq_zero (Or.inl (by decide : 0+1 < 2))
    (a := a) (e := ε) (fun i w => (h.2 i w).2) v j (v.2.1.2 2 e rfl j hj) hg

/-- After the first-block multiplier, two crossings move the second discrete
window into positions one and two. -/
def RealDoubleWallLanding : Prop :=
  ∀ {d e : ComplexCharacterData} {a a' a'' : Fin 4 → ℂ} {ε ε' ε'' : Fin 4 → Fin 2}
    {μ ν ξ : ℤ → ℂ} (h : RotationData (pair d e) 0 μ a ε)
    (h' : RotationData (PL (expo a) ε) 1 ν a' ε')
    (h'' : RotationData (PL (expo a') ε') 2 ξ a'' ε''),
    expo a 2 = e.exponent + e.weight.natAbs/2 → expo a 3 = e.exponent - e.weight.natAbs/2 →
    (ε 1).val = 1 → (ε 2).val = (e.weight.natAbs+1)%2 → (ε 3).val = 0 →
    IsRecurrent (2 - (e.weight.natAbs : ℂ)) (((e.weight.natAbs+2)%2 : ℕ) : ℤ) ν →
    IsSymmetric (((e.weight.natAbs+2)%2 : ℕ) : ℤ) ((-1)^((e.weight.natAbs+2)%2)) ν →
    IsRecurrent 2 1 ξ → IsSymmetric 1 (-1) ξ →
    ∀ (v : KF 4 (pair d e)) (j : ℤ), |j| < (e.weight.natAbs : ℤ) → ∀ κ ∈ unitaryCompact ℝ 4,
      blockFourierCoefficient 4 1 j (frobMap h'' (frobMap h' (frobMap h v))) κ = 0

#check RealDoubleWallLanding

theorem realDoubleWallLanding : RealDoubleWallLanding := by
  intro d e a a' a'' ε ε' ε'' μ ν ξ h h' h'' ht hb h1 h2 h3 hr hs hr' hs' v j hj κ hκ
  let b := charData (ε 0) (expo a 0)
  let c := charData (ε 1) (expo a 1)
  have hc : c.parity.val = 1 := h1
  have he : Even ((((e.weight.natAbs+2)%2 : ℕ) : ℤ) -
      ((e.weight.natAbs + 1 + c.parity.val : ℕ) : ℤ)) := by rw [Int.even_iff]; omega
  refine RealSwapLandingInStages.realSwapLandingInStages.2 4 [.character b] [] c e
    (2 - (e.weight.natAbs : ℂ)) ν ξ (frobMap h v).val (frobMap h' (frobMap h v)).val
    (frobMap h'' (frobMap h' (frobMap h v))).val rfl
    (RealSwapLandingMirror.isRecurrent_congr hr he)
    (RealSwapLandingMirror.isSymmetric_congr hs he (RealInterlacedJacquet.neg_one_pow_congr (by omega)))
    (by rw [sub_add_cancel,hc,Nat.cast_one]; exact hr')
    (by rw [hc,Nat.cast_one,pow_one]; exact hs')
    (keep_second h ht hb h2 h3 v) (frobMap h' (frobMap h v)).2.1.1.1.continuous
    (frobMap h'' (frobMap h' (frobMap h v))).2.1.1.1.continuous ?_ ?_ κ hκ j
    (by rwa [Int.abs_eq_natAbs e.weight])
  · intro g hg k
    exact blockFourierCoefficient_frobFun h41 (a := a') (e := ε') (μ := ν)
      (fun i w => (h'.2 i w).2) (frobMap h v) hg k
  · intro g hg k
    exact blockFourierCoefficient_frobFun h42 (a := a'') (e := ε'') (μ := ξ)
      (fun i w => (h''.2 i w).2) (frobMap h' (frobMap h v)) hg k

end Langlands.NormalizedIntertwining.Archimedean.Wall
