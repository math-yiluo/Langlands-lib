import Langlands.Endoscopy.Weighted.PairedSplitting
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The two standard maximal proper Levi subgroups of split SL₃ -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily
open scoped RealInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A plane or higher-dimensional space with flats indexed by their directions
of orthogonal displacement. Restrict the index set to recover a Levi arrangement. -/
def directionFlats (V : Submodule ℝ E) : LeviSpaces (Set.Iic V) E where
  flat S := S.valᗮ ⊓ V
  antitone := fun _ _ h => inf_le_inf (Submodule.orthogonal_le h) le_rfl
  injective := by
    intro S T h
    exact Subtype.ext ((Submodule.orthogonal_inf_orthogonal_inf_of_le S.property).symm.trans
      ((congrArg (fun W : Submodule ℝ E => Wᗮ ⊓ V) h).trans
        (Submodule.orthogonal_inf_orthogonal_inf_of_le T.property)))

@[simp] theorem directionFlats_relative (V : Submodule ℝ E) (S : Set.Iic V) :
    (directionFlats V).relative S = S.val := by
  change ((⊥ : Submodule ℝ E)ᗮ ⊓ V) ⊓ (S.valᗮ ⊓ V)ᗮ = S.val
  rw [Submodule.bot_orthogonal_eq_top, top_inf_eq, inf_comm]
  exact Submodule.orthogonal_inf_orthogonal_inf_of_le S.property

end

namespace SplitA2

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The two simple coroots in diagonal coordinates. -/
def a : E := !₂[1, -1, 0]
def b : E := !₂[0, 1, -1]
def plane : Submodule ℝ E := (ℝ ∙ a) ⊔ (ℝ ∙ b)

abbrev Directions := Set.Iic plane
def A : Directions := ⟨ℝ ∙ a, Set.mem_Iic.mpr (show ℝ ∙ a ≤ plane from le_sup_left)⟩
def B : Directions := ⟨ℝ ∙ b, Set.mem_Iic.mpr (show ℝ ∙ b ≤ plane from le_sup_right)⟩
def L : Directions := ⟨plane, Set.mem_Iic.mpr le_rfl⟩
def flats := directionFlats plane

/-- Coordinates on the full cocharacter lattice in the two simple coroots. -/
def cocharacter : (ℤ × ℤ) →+ E where
  toFun p := p.1 • a + p.2 • b
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel

/-- The relations for a line are the cocharacters along that line. -/
def presentation : CenterPresentation Directions (ℤ × ℤ) E where
  relations S := S.val.toAddSubgroup.comap cocharacter
  mono := fun _ _ h _ hx => h hx
  q := cocharacter
  base := fun _ hx => hx
  faithful := fun _ _ hx => hx.1

theorem center_eq : presentation.center A ⊓ presentation.center B = presentation.center L := by
  rw [presentation.center_inf, CenterPresentation.center]
  congr 1
  apply le_antisymm (sup_le (presentation.mono A.property) (presentation.mono B.property))
  rintro ⟨m,n⟩ _
  have ha : (m, 0) ∈ presentation.relations A := by
    change cocharacter (m, 0) ∈ ℝ ∙ a
    simp only [cocharacter, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_smul, add_zero]
    exact (ℝ ∙ a).toAddSubgroup.zsmul_mem (Submodule.mem_span_singleton_self a) m
  have hb : (0, n) ∈ presentation.relations B := by
    change cocharacter (0, n) ∈ ℝ ∙ b
    simp only [cocharacter, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_smul, zero_add]
    exact (ℝ ∙ b).toAddSubgroup.zsmul_mem (Submodule.mem_span_singleton_self b) n
  exact AddSubgroup.mem_sup.mpr ⟨_, ha, _, hb, by simp⟩

/-- Ambient and projected cocharacter parallelotope volumes. -/
def volT := gramVolume ![a, b]
def volA := gramVolume ![(flats.flat A).starProjection b]
def volB := gramVolume ![(flats.flat B).starProjection a]

theorem volT_eq : volT = Real.sqrt 3 := by
  unfold volT gramVolume
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => ⟪![a, b] i, ![a, b] j⟫
  trans Real.sqrt M.det
  · congr 2
  rw [Matrix.det_fin_two]
  unfold M
  norm_num [a, b, PiLp.inner_apply, Fin.sum_univ_succ]

/-- The center index in this proper pair, its Jacobian and both orders of the
covolume ratio in the absence of torsion. The full Levi has volume one. -/
def ComputationStatement : Prop :=
  ⊥ < A ∧ A < L ∧ ⊥ < B ∧ B < L ∧
  (presentation.center L).relIndex (presentation.center A ⊓ presentation.center B) = 1 ∧
  flats.d L A B = Real.sqrt 3 / 2 ∧ flats.e presentation.center L A B = Real.sqrt 3 / 2 ∧
  volT = Real.sqrt 3 ∧ volA = Real.sqrt (3 / 2) ∧ volB = Real.sqrt (3 / 2) ∧
  flats.d L A B * volT / (volA * volB) = 1 ∧
  flats.d L A B * (volA * volB) / volT = 3 / 4

end SplitA2
end Langlands.Endoscopy.Weighted
