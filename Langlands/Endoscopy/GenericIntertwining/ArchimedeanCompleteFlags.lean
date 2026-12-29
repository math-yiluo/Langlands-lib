import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBlockHeight
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagReturn

/-! # Standard complete flags and their split coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.Shimura.KottwitzDual
  SelfDualBlocks EvenOrthogonal.MatrixModel SmoothModel

variable {N : ℕ}

/-- Centered labels, spaced by two so that they are integral for both parities. -/
def completeLabel (i : Fin N) : ℤ := 2 * (i.val : ℤ) + 1 - N

theorem completeLabel_strictMono : StrictMono (@completeLabel N) := by
  intro i j h
  unfold completeLabel
  omega

theorem completeLabel_selfDual : IsSelfDual (@completeLabel N) := by
  intro i
  unfold completeLabel
  rw [Fin.val_rev]
  omega

abbrev glRealComplete (N : ℕ) : FlagPair (glReal N) completeLabel := glRealFlag _

abbrev glComplexComplete (N : ℕ) : FlagPair (glComplex N) completeLabel := glComplexFlag _

abbrev unitaryComplete (N : ℕ) : FlagPair (unitaryReal N) completeLabel :=
  unitaryFlag _ completeLabel_selfDual

abbrev bcComplete (b : SplitBC.Family) (n : ℕ) (K : Type*) [RCLike K]
    [IsModuleTopology ℝ (SplitBC.Mat b n K)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (SplitBC.Mat b n K)).IsPositive) :
    FlagPair (bcGroup b n K hp) completeLabel := bcFlag b n K hp _ completeLabel_selfDual

abbrev specialComplete (m : ℕ) (K : Type*) [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive) :
    FlagPair (specialGroup _ (evenModel m true K hp) rfl) completeLabel :=
  specialFlag m true K hp _ (fun i => completeLabel_selfDual i)

namespace FlagPair

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G}
  {lab : Fin N → ℤ} (P : FlagPair R lab) (hl : Function.Injective lab)

include hl

theorem scalar_of_injective : P.HasScalarSplit := by
  intro X hx
  have h := ((P.mem_leviLie_iff X).mp (P.pair.splitPart_le_leviLie hx)).2
  exact ⟨fun i j hij => h i j (hl.ne hij), fun i j he => by rw [hl he]⟩

theorem mem_levi_iff_diagonal (g : G) : g ∈ P.pair.leviSubgroup ↔ (R.toUnits g).val.IsDiag := by
  rw [P.mem_levi_iff_of_scalar (P.scalar_of_injective hl)]
  exact ⟨fun h i j hij => h i j (hl.ne hij), fun h i j hij => h (fun e => hij (congrArg lab e))⟩

/-- The principal block is a singleton at every coordinate. -/
theorem singleton_block (i : Fin N) : (P.labelBlock (P.scalar_of_injective hl) i).indices = {i} := by
  ext j
  simp [labelBlock,hl.eq_iff]

theorem determinant_entry (z : P.pair.leviSubgroup) (i : Fin N) :
    ((P.labelBlock (P.scalar_of_injective hl) i).determinant z : K) = (R.toUnits z).val i i := by
  let B := P.labelBlock (P.scalar_of_injective hl) i
  let : Unique B.indices := {
    default := ⟨i,B.mem⟩
    uniq := fun j => Subtype.ext (Finset.mem_singleton.mp (P.singleton_block hl i ▸
      (show j.val ∈ (P.labelBlock (P.scalar_of_injective hl) i).indices from j.property))) }
  rw [B.determinant_val, Matrix.det_unique]
  rfl

theorem splitCoord_diagonal (hd : R.dagger = AlgebraInvolution.ofStar) (z : P.pair.leviSubgroup) :
    (P.pair.splitCoord z).val = Matrix.diagonal (fun i => (Real.log ‖(R.toUnits z).val i i‖ : K)) := by
  rw [P.splitCoord_eq_diagonal hd (P.labelBlock (P.scalar_of_injective hl))]
  congr 1
  funext i
  have hf : 0 < Module.finrank ℝ K := Module.finrank_pos
  have hn : 0 < (Module.finrank ℝ K : ℝ) := by exact_mod_cast hf
  rw [P.determinant_entry hl, P.singleton_block hl, Finset.card_singleton, Nat.cast_one, mul_one,
    localAbs, Real.log_pow, mul_div_cancel_left₀ _ hn.ne']

theorem mem_zeroLevi_iff_norm (hd : R.dagger = AlgebraInvolution.ofStar) (g : G) :
    g ∈ P.pair.zeroLeviSubgroup ↔ (R.toUnits g).val.IsDiag ∧ ∀ i, ‖(R.toUnits g).val i i‖ = 1 := by
  rw [← P.mem_levi_iff_diagonal hl]
  by_cases hg : g ∈ P.pair.leviSubgroup
  · rw [and_iff_right hg, P.mem_zeroLevi_iff_det hd (P.labelBlock (P.scalar_of_injective hl)) ⟨g,hg⟩]
    apply forall_congr'
    intro i
    rw [P.determinant_entry hl,localAbs]
    have hf : 0 < Module.finrank ℝ K := Module.finrank_pos
    simpa only [one_pow] using
      (pow_left_inj₀ (norm_nonneg ((R.toUnits g).val i i)) zero_le_one hf.ne')
  · exact ⟨fun h => False.elim (hg h.1), fun h => False.elim (hg h.1)⟩

omit hl

variable (Q : FlagPair R completeLabel)

theorem complete_minimal : Q.pair.IsMinimal := Q.minimal_of_injective completeLabel_strictMono.injective

theorem complete_levi (g : G) : g ∈ Q.pair.leviSubgroup ↔ (R.toUnits g).val.IsDiag :=
  Q.mem_levi_iff_diagonal completeLabel_strictMono.injective g

theorem complete_induction (g : G) : g ∈ Q.pair.inductionSubgroup ↔
    ∀ i j, j < i → (R.toUnits g).val i j = 0 := by
  rw [Q.mem_induction_iff_of_scalar (Q.scalar_of_injective completeLabel_strictMono.injective)]
  simp only [IsUpper, completeLabel_strictMono.lt_iff_lt]

theorem complete_unipotent (g : G) : g ∈ Q.pair.nilradicalSubgroup ↔
    (∀ i j, j < i → (R.toUnits g).val i j = 0) ∧ ∀ i, (R.toUnits g).val i i = 1 := by
  rw [Q.mem_nilradicalSubgroup_iff]
  simp [IsUpper, IsUnitDiagonal, completeLabel_strictMono.lt_iff_lt, completeLabel_strictMono.injective.eq_iff]

end FlagPair
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
