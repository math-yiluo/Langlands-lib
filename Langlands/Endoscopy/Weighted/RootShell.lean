import Langlands.Endoscopy.Weighted.RadicalCosets
import Langlands.Endoscopy.Weighted.CorootPoint
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs

/-! # Transverse representatives from a root homomorphism of SL₂ -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Plancherel Nonstandard InvariantFrame RationalLie Matrix
open Langlands.GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

section Residues
open LocalField IsLocalRing

/-- A section of reduction chosen to preserve zero. -/
def residueLift (j : LocalField.ResidueField F) : FML.ringOfIntegers F :=
  open Classical in if j = 0 then 0 else (residue_surjective j).choose

theorem residue_lift_eq (j : LocalField.ResidueField F) : residue _ (residueLift j) = j := by
  unfold residueLift
  split_ifs with h
  · exact (map_zero _).trans h.symm
  · exact (residue_surjective j).choose_spec

/-- Representatives of the first fractional ideal modulo the valuation ring. -/
def poleLift (j : LocalField.ResidueField F) : F := (residueLift j : F) / uniformizer F

theorem poleLift_zero : poleLift (0 : LocalField.ResidueField F) = 0 := by
  simp [poleLift, residueLift]

theorem poleLift_sub {j k : LocalField.ResidueField F} (hne : j ≠ k) :
    ∃ s : Fˣ, (s : F) = poleLift j - poleLift k ∧ (fieldOrderUnits F s).toAdd = -1 := by
  let r := residueLift j - residueLift k
  have hr : FML.ord F (r : F) = 0 := by
    refine le_antisymm (le_of_not_gt fun h => hne ?_)
      ((FML.ord_nonneg_iff_mem_integer F _).mpr r.property)
    have hz := (residue_eq_zero_iff _).mpr ((FML.mem_maximalIdeal_iff_ord_pos F r).mpr h)
    dsimp only [r] at hz
    rwa [map_sub, residue_lift_eq, residue_lift_eq, sub_eq_zero] at hz
  have hr' : (r : F) ≠ 0 := by intro h; rw [h, FML.ord_zero] at hr; simp at hr
  let s := Units.mk0 ((r : F) / uniformizer F) (div_ne_zero hr' (uniformizer_ne_zero F))
  refine ⟨s, ?_, ?_⟩
  · rw [poleLift, poleLift, ← sub_div]
    rfl
  have h : (s : F) * uniformizer F = r := div_mul_cancel₀ _ (uniformizer_ne_zero F)
  rw [← h, FML.ord_mul, fieldOrderUnits_ord, ord_uniformizer] at hr
  have hh : (fieldOrderUnits F s).toAdd + 1 = 0 := by exact_mod_cast hr
  omega

theorem poleLift_ne_zero {j : LocalField.ResidueField F} (hj : j ≠ 0) :
    ∃ s : Fˣ, (s : F) = poleLift j ∧ (fieldOrderUnits F s).toAdd = -1 := by
  simpa only [poleLift_zero, sub_zero] using poleLift_sub hj

theorem inverse_integral_of_pole {s : Fˣ} (hs : (fieldOrderUnits F s).toAdd = -1) :
    (-((s⁻¹ : Fˣ) : F)) ∈ 𝒪[F] := by
  rw [← FML.ord_nonneg_iff_mem_integer, FML.ord_neg, fieldOrderUnits_ord, map_inv,
    toAdd_inv, hs]
  norm_num

end Residues

section Matrices
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem upper_sub (s t : F) : (sl2Upper t)⁻¹ * sl2Upper s = sl2Upper (s - t) := by
  rw [inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  change !![1, s; (0 : F), 1] = !![1, t; 0, 1] * !![1, s - t; 0, 1]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem upper_zero : sl2Upper (0 : F) = 1 := by
  simpa using (upper_sub (0 : F) 0).symm

private theorem lower_upper_lower :
    sl2Lower (-1 : F) * sl2Upper 1 * sl2Lower (-1) = sl2Weyl := by
  apply Subtype.ext
  change !![1, 0; (-1 : F), 1] * !![1, 1; 0, 1] * !![1, 0; -1, 1] = !![0, 1; -1, 0]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Matrices

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace LocalLevi
variable (C)

/-- A root homomorphism with integral root coordinates and the indicated
restriction of every rational Levi character to the diagonal. -/
structure RootHom (a b : Fin (C.parabolics.n + 1)) (i : D.I) where
  map : SpecialLinearGroup (Fin 2) F →* rationalPoints C.G
  upper (t : F) : map (sl2Upper t) ∈ C.radical (C.chartVector a)
  lower (t : F) : map (sl2Lower t) ∈ C.radical (C.chartVector b)
  upper_mem (t : F) : t ∈ 𝒪[F] → map (sl2Upper t) ∈ C.B.integralPoints
  lower_mem (t : F) : t ∈ 𝒪[F] → map (sl2Lower t) ∈ C.B.integralPoints
  diag (s : Fˣ) : ∃ m : rationalPoints C.M, map (sl2Diag s) = rationalPoints.map C.i m ∧
    ∀ χ : rationalCharacters C.M, rationalCharacterEval χ m =
      s ^ D.datum.toLinearMap (LeviHeight.restrict C.P C.L χ) (D.datum.coroot i)

namespace RootHom
variable {C} {a b : Fin (C.parabolics.n + 1)} {i : D.I} (P : C.RootHom a b i)

/-- In the chosen upper coordinate the adjoint displacement of the Lie
point is linear with coefficient in the uniformizer times the lattice. -/
def TransverseAction (z : Space C.G) : Prop := ∃ X ∈ RationalLie.lattice C.B, ∀ t : F,
  (P.map (sl2Upper t))⁻¹ • z = z + (t * LocalField.uniformizer F) • X

theorem weyl_mem : P.map sl2Weyl ∈ C.B.integralPoints := by
  have hl := P.lower_mem (-1) ((𝒪[F]).neg_mem (𝒪[F]).one_mem)
  rw [← lower_upper_lower, map_mul, map_mul]
  exact C.B.integralPoints.mul_mem (C.B.integralPoints.mul_mem hl (P.upper_mem 1 (𝒪[F]).one_mem)) hl

theorem oppositePole {s : Fˣ} (hs : (fieldOrderUnits F s).toAdd = -1) :
    C.OppositePole b i (P.map (sl2Upper (s : F))) := by
  obtain ⟨m, hm, hχ⟩ := P.diag s
  let t := -((s⁻¹ : Fˣ) : F)
  let l := P.map (sl2Lower t)
  have hl : l ∈ C.B.integralPoints := P.lower_mem t (inverse_integral_of_pole hs)
  refine ⟨l⁻¹, (C.radical _).inv_mem (P.lower t), m, ?_, P.map sl2Weyl * l⁻¹,
    C.B.integralPoints.mul_mem P.weyl_mem (C.B.integralPoints.inv_mem hl), ?_⟩
  · intro χ
    rw [rationalCharacterValuation_apply, hχ, map_zpow, toAdd_zpow, hs,
      zsmul_eq_mul, mul_neg_one, Int.cast_id]
  · have h := congrArg P.map (sl2Lower_mul_sl2Upper_mul_sl2Lower s)
    simp only [map_mul, hm] at h
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    exact h

theorem representatives (U : LocalLieFamily C e) (he : InvariantFrame ρ e)
    (hd : Module.finrank ℝ (relativeFlat e ρ S Set.univ) = 1)
    (hab : a ≠ b) (hi : i ∉ S) {z : Space C.G} (hz : z ∈ RationalLie.lattice C.B)
    (ht : P.TransverseAction z) : Nonempty (C.RadicalRepresentatives a b i z) := by
  obtain ⟨X, hX, hact⟩ := ht
  refine ⟨⟨fun j => P.map (sl2Upper (poleLift j)), fun j => P.upper _, ?_, ?_, ?_⟩⟩
  · intro j
    rw [hact, poleLift, div_mul_cancel₀ _ (LocalField.uniformizer_ne_zero F)]
    exact C.B.lieLattice.add_mem (x := (GenericLie.equiv ↥𝒪[F] C.G).symm z) hz
      (C.B.lieLattice.smul_mem (residueLift j)
        (show (GenericLie.equiv ↥𝒪[F] C.G).symm X ∈ C.B.lieLattice from hX))
  · intro j k h
    by_contra hjk
    obtain ⟨s, hs, hval⟩ := poleLift_sub (Ne.symm hjk)
    rw [← map_inv, ← map_mul, upper_sub, ← hs] at h
    have hp : S ≠ Set.univ := fun hS => hi (hS.symm ▸ Set.mem_univ i)
    have hw := U.fullWeight_integral hp h
    rw [U.fullWeight_of_oppositePole he hd hab (P.upper _) (P.oppositePole hval), norm_eq_zero] at hw
    apply hi
    apply C.invariantCut.root_of_coroot_mem he
    have hv := (fixedFlat e ρ S).sub_starProjection_mem_orthogonal (vector e (D.datum.coroot i))
    rwa [hw, sub_zero] at hv
  · intro j h
    by_cases hj : j = 0
    · rw [hj, poleLift_zero, upper_zero, map_one] at h
      exact (h C.B.integralPoints.one_mem).elim
    obtain ⟨s, hs, hval⟩ := poleLift_ne_zero hj
    rw [← hs]
    exact P.oppositePole hval

end RootHom
end LocalLevi
end Langlands.Endoscopy.Weighted
