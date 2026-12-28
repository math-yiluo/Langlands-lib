import Langlands.Endoscopy.Classification.ComponentCosets
import Langlands.Endoscopy.Classification.FiberGenerators

/-! # Finite character tables for the determinant tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- One coordinate per distinct label. -/
def characterValues : SchwartzBruhat (B.group x).X →ₗ[ℂ] ((B.packet x).Support → ℂ) :=
  LinearMap.pi fun c => (B.group x).theta c.val

/-- Sum over occurrences, even when several have the same label. -/
def weightRow (s : A (B.P x).I) : ((B.packet x).Support → ℂ) →ₗ[ℂ] ℂ where
  toFun y := ∑ j, B.sign x j s * y ((B.packet x).toSupport j)
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]

structure CharacterLevel where
  level : OpenSubgroup (B.group x).X
  compact : IsCompact (level : Set (B.group x).X)
  basis : ∀ d : ZMod 2, LocalGroup.CosetBasis (H := B.group x) (B.characterValues x) d level compact

variable {B x}
namespace CharacterLevel

theorem exists_inside (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (U : OpenSubgroup (B.group x).X) : ∃ C : B.CharacterLevel x, C.level ≤ U := by
  obtain ⟨V,hv,hu,⟨b⟩⟩ := LocalGroup.CosetBasis.common (H := B.group x) (B.characterValues x) U
  exact ⟨⟨V,hv,b⟩,hu⟩

variable (C : B.CharacterLevel x)

theorem bound (d : ZMod 2) : (C.basis d).n ≤ Fintype.card (B.packet x).Support := by
  simpa only [Module.finrank_fintype_fun_eq_card] using (C.basis d).bound

/-- Columns indexed by the chosen cosets on side `d`. -/
def column (d : ZMod 2) (j : Fin (C.basis d).n) : (B.packet x).Support → ℂ :=
  B.characterValues x ((C.basis d).test j).val

/-- Rows at zero and at the individual block generators are tested on the
component complementary to their determinant. -/
def Orthogonal : Prop :=
  ∀ s : A (B.P x).I, (s = 0 ∨ ∃ l, s = e l) →
    let d := (B.P x).family.det s + 1
    ∀ j, B.weightRow x s (C.column d j) = 0

private theorem weight_zero (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) (B.packet x) (s + (B.P x).sArthur) f = 0 ↔
      B.weightRow x s (B.characterValues x f) = 0 := by
  have eq : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  have hn : (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  rw [ECR.Spectrum.distribution, add_assoc, eq, add_zero, mul_eq_zero, or_iff_right hn]
  rfl

theorem orthogonal_iff : C.Orthogonal ↔ ECR.Spectrum.GeneratorVanish (B.packet x) := by
  constructor
  · intro h s hs f hf
    apply (weight_zero s f).mpr
    exact ((C.basis _).detects (B.weightRow x s)).mpr (h s hs) ⟨f,hf⟩
  intro h s hs _ j
  let f := (C.basis ((B.P x).family.det s + 1)).test j
  exact (weight_zero s f.val).mp (h s hs f.val f.property)

theorem evenAction_iff (hc : (B.packet x).ConstantOnFibers)
    (hp : 0 < x.G.degree) (reg : B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular)
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b) :
    B.EvenAction x ↔ (B.C.kind (B.P x).group = .evenO → C.Orthogonal) := by
  rw [evenAction_iff_generators_of_constant hc hp reg hd, C.orthogonal_iff]

end CharacterLevel

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}

private theorem shift_letter (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I) :
    wholeWord B x (s + (B.P x).sArthur) = (whole B x).residualLetter s := by
  have eq : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  simp only [wholeWord, add_assoc, eq, add_zero, residualLetter]

private theorem whole_shift (w : (whole B x).Word) :
    wholeWord B x ((whole B x).component w + (B.P x).sArthur) = w := by
  rw [shift_letter, whole_component]
  obtain ⟨y,s⟩ := w
  rw [whole_weyl y]
  rfl

/-- The finite character criterion applies to the identity parabolic before
establishing the intertwining relation at the target. -/
theorem WholeModel.generatorTests_iff_orthogonal (m : R.WholeModel x) (C : B.CharacterLevel x) :
    R.GeneratorTests (whole B x) ↔ C.Orthogonal := by
  rw [C.orthogonal_iff]
  constructor
  · intro h s hs f hf
    rw [← m.value, shift_letter]
    refine h _ ?_ f ?_
    · rcases hs with rfl | ⟨j,rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨j,rfl⟩)
    · rwa [whole_component]
  intro h w hw f hf
  have hv := h _ hw.basic.2 f hf
  rwa [← m.value, whole_shift] at hv

theorem generatorTests_iff_of_alir (C : B.CharacterLevel x) (h : R.ALIR x) (p : B.Presentation x) :
    R.GeneratorTests p ↔ C.Orthogonal := by
  rw [C.orthogonal_iff, generatorTests_iff R p h]

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
