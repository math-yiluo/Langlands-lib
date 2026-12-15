import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalWeightHeight

/-! # Central lowering by the heights of a bounded weight basis -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open VoganThetaParabolic JacquetTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  (b : Module.Basis I ℂ V) (g : I → ℤ) (r : ℤ)

private def diagonalHeightSpace : Submodule ℂ V where
  carrier := {x | ∀ i, g i < r → b.equivFun x i = 0}
  zero_mem' := by intro i _; simp
  add_mem' := by intro x y hx hy i hi; simp only [map_add, Pi.add_apply, add_zero, hx i hi, hy i hi]
  smul_mem' := by intro a x hx i hi; simp only [map_smul, Pi.smul_apply, smul_zero, hx i hi]

private def diagonalHeightProj : V →ₗ[ℂ] V where
  toFun x := b.equivFun.symm (fun i => if g i = r then b.equivFun x i else 0)
  map_add' x y := by
    rw [← map_add]; congr 1; funext i; by_cases h : g i = r <;> simp [h]
  map_smul' a x := by
    simp only [RingHom.id_apply, ← map_smul]; congr 1; funext i
    by_cases h : g i = r <;> simp [h]

private theorem diagonalHeightProj_apply (x : V) (i : I) :
    b.equivFun (diagonalHeightProj b g r x) i = if g i = r then b.equivFun x i else 0 := by
  change b.equivFun (b.equivFun.symm (fun j => if g j = r then b.equivFun x j else 0)) i = _
  rw [LinearEquiv.apply_symm_apply]

private theorem diagonalHeightSum (A : Module.End ℂ V) (x : V) (i : I) :
    b.equivFun (A x) i = ∑ j, b.equivFun x j * b.equivFun (A (b j)) i := by
  conv => lhs; rw [← b.sum_equivFun x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem diagonalHeightMap (A D : Module.End ℂ V)
    (h : ∀ i j, (g i < g j → b.equivFun (A (b j)) i = 0) ∧
      b.equivFun (D (b j)) i = if g i = g j then b.equivFun (A (b j)) i else 0)
    (x : diagonalHeightSpace b g r) :
    A x.val ∈ diagonalHeightSpace b g r ∧
    diagonalHeightProj b g r (A x.val) = D (diagonalHeightProj b g r x.val) := by
  have hx : ∀ j, g j < r → b.equivFun x.val j = 0 := x.property
  constructor
  · intro i hi
    rw [diagonalHeightSum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : g j < r
    · rw [hx j hj, zero_mul]
    · rw [(h i j).1 (by omega), mul_zero]
  · apply b.equivFun.injective
    funext i
    rw [diagonalHeightProj_apply, diagonalHeightSum b A, diagonalHeightSum b D]
    by_cases hi : g i = r
    · rw [ite_eq_left hi]
      apply Finset.sum_congr rfl
      intro j _
      rw [diagonalHeightProj_apply, (h i j).2]
      rcases lt_trichotomy (g j) r with hj|hj|hj
      · simp [hx j hj]
      · simp [hj, hi]
      · simp [hj.ne', (h i j).1 (by omega)]
    · rw [ite_eq_right hi, eq_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [diagonalHeightProj_apply, (h i j).2]
      by_cases hj : g j = r <;> simp [hj, hi]

private theorem diagonalHeightKer (x : diagonalHeightSpace b g r)
    (hx : diagonalHeightProj b g r x.val = 0) : x.val ∈ diagonalHeightSpace b g (r+1) := by
  intro i hi
  by_cases he : g i = r
  · simpa [diagonalHeightProj_apply, he] using congrArg (fun y => b.equivFun y i) hx
  exact x.property i (by omega)

private theorem diagonalHeightEnds : ∃ (s : ℤ) (k : ℕ),
    diagonalHeightSpace b g s = ⊤ ∧ diagonalHeightSpace b g (s + k) = ⊥ := by
  let M := ∑ i, (g i).natAbs
  have h (i : I) : (g i).natAbs ≤ M :=
    Finset.single_le_sum (f := fun i => (g i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨-(M : ℤ), 2*M+1, eq_top_iff.mpr ?_, eq_bot_iff.mpr ?_⟩
  · intro x _ i hi
    have := h i
    omega
  · intro x hx
    change x = 0
    apply b.equivFun.injective
    funext i
    rw [map_zero, Pi.zero_apply]
    have := h i
    exact hx i (by omega)
end

variable {n : ℕ} (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (B : BlockShape n)
  (C : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (m : ℕ) (c : ℕ × ℕ)
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (a : Fin B.length → ℂ)
  (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)

local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "τ" => translationScalarTwist (LieHom.comp (ModuleRep.lieAction (Q.restrictCoefficient C)) Q.leviToLie) α
local notation "π" => translationScalarTwist (ModuleRep.lieAction (Q.restrictCoefficient C)) (α.comp Q.projection)

/-- Separation from every bounded blockwise monotone weight gives a central
annihilator on coinduction with value one at the excluded character. -/
def RealDiagonalWeightLoweringStatement : Prop :=
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  (∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j) →
  RealDiagonalWeightBasis σ hσ C m c →
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = a (blockIndex B i)) →
  (∀ w : Fin n → ℝ, RealDiagonalWeightBounds m c w → (∀ k, Monotone fun j => w (B.index k j)) →
    χ ≠ realPairedNormalizedCharacter σ hσ (realDiagonalWeightParameter B a w)) →
  CoinductionCenterLowers.{0,0,0,0} Q π χ ⊤ ⊥

theorem realDiagonalWeightLowering :
    RealDiagonalWeightLoweringStatement e σ hσ Q hQ B C m c α a χ := by
  intro hProjection hGrade hb hUpper hα hsep
  obtain ⟨I, hI, b, g, h⟩ := realDiagonalWeightHeight e σ hσ C Q α m c hb hQ hProjection
  let _ : FiniteDimensional ℂ C.Space :=
    FiniteDimensional.of_injective b.equivFun.toLinearMap b.equivFun.injective
  let H := diagonalHeightSpace b g
  have step (r : ℤ) : CoinductionCenterLowers.{0,0,0,0} Q π χ (H r) (H (r+1)) := by
    let q := (diagonalHeightProj b g r).comp (H r).subtype
    let p := blockRealCenterProjection σ hσ B e Q hQ hProjection hGrade
    apply thetaParabolicFiniteLayer Q p π χ _ _ τ q _ _ _
    · intro U Y _ _ _ _ ξ f ψ hs hf hψ
      obtain ⟨w, hw, hm, he⟩ := realDiagonalWeightCharacter e σ hσ Q hQ hProjection B hGrade
        C m c α a hb hUpper hα U Y ξ f ψ hs hf hψ
      exact fun heq => hsep w hw hm (heq.trans he)
    · exact fun z => (blockRealCenterProjection_eq σ hσ B e Q hQ hProjection hGrade hUpper z).1
    · intro X x
      obtain ⟨hx,he⟩ := diagonalHeightMap b g r _ _ (h X) x
      exact ⟨hx,he⟩
    · exact diagonalHeightKer b g r
  obtain ⟨s,k,hs,hk⟩ := diagonalHeightEnds b g
  have iter (j : ℕ) : CoinductionCenterLowers.{0,0,0,0} Q π χ (H s) (H (s+j)) := by
    induction j with
    | zero => simp only [Nat.cast_zero, add_zero]; exact .refl _ _ _ _
    | succ j ih => rw [Nat.cast_succ, ← add_assoc]; exact ih.trans (step _)
  simpa only [H,hs,hk] using iter k

#check RealDiagonalWeightLoweringStatement
end Langlands.NormalizedIntertwining.Archimedean
