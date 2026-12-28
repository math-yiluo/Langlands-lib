import Langlands.Endoscopy.Classification.CharacterLevels
import Mathlib.Algebra.Module.Submodule.Union

/-! # One test per component for all signed character sums -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace CharacterLevel

/-- Allow every assignment of a sign to each occurrence, independently of the pairing. -/
def signRow (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (ε : (B.packet x).Occ → ZMod 2) :
    ((B.packet x).Support → ℂ) →ₗ[ℂ] ℂ where
  toFun y := ∑ j, parityCharacter (ε j) * y ((B.packet x).toSupport j)
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]

variable (C : B.CharacterLevel x) (d : ZMod 2)

/-- The test is in the span of the chosen indicators, and detects every signed row. -/
structure Probe where
  test : (B.group x).SideTest d
  mem : test.val ∈ Submodule.span ℂ (Set.range fun j => ((C.basis d).test j).val)
  detects : ∀ ε, signRow B x ε (B.characterValues x test.val) = 0 →
    ∀ j, signRow B x ε (C.column d j) = 0

theorem probe_exists : Nonempty (C.Probe d) := by
  let E := SchwartzBruhat (B.group x).X
  let U : Submodule ℂ E := Submodule.span ℂ (Set.range fun j => ((C.basis d).test j).val)
  let I := {ε : (B.packet x).Occ → ZMod 2 // ∃ j, signRow B x ε (C.column d j) ≠ 0}
  let L (i : I) : Module.Dual ℂ E := (signRow B x i.val).comp (B.characterValues x)
  have nontrivial (i : I) : ∃ f ∈ U, L i f ≠ 0 := by
    obtain ⟨j,hj⟩ := i.property
    exact ⟨_,Submodule.subset_span (Set.mem_range_self j),hj⟩
  obtain ⟨f,hf,h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists U L nontrivial
  have side : ∀ y, (B.group x).side y ≠ d → f y = 0 := by
    intro y hy
    clear h
    induction hf using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      exact ((C.basis d).test j).property y hy
    | zero => rfl
    | add a b _ _ ha hb => change a y + b y = 0; rw [ha,hb,add_zero]
    | smul c a _ ha => change c • a y = 0; rw [ha,smul_zero]
  refine ⟨⟨⟨f,side⟩,hf,?_⟩⟩
  intro ε he j
  by_contra hn
  exact h ⟨ε,j,hn⟩ he

variable {C d}

private theorem signRow_eq (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I) :
    ∃ ε, signRow B x ε = B.weightRow x s := by
  have vals (j : (B.packet x).Occ) : ∃ e, parityCharacter e = B.sign x j s := by
    have sq : B.sign x j s * B.sign x j s = 1 := by
      have h : s + s = 0 := funext fun k => CharTwo.add_self_eq_zero (s k)
      rw [sign, ← AddChar.map_add_eq_mul, ← map_add, h, map_zero, AddChar.map_zero_eq_one]
    rcases mul_self_eq_one_iff.mp sq with h | h
    · exact ⟨0, (AddChar.map_zero_eq_one _).trans h.symm⟩
    exact ⟨1, by simp [h,parityCharacter]⟩
  choose ε he using vals
  refine ⟨ε,LinearMap.ext fun y => ?_⟩
  change ∑ j, parityCharacter (ε j) * y ((B.packet x).toSupport j) =
    ∑ j, B.sign x j s * y ((B.packet x).toSupport j)
  simp only [he]

namespace Probe
variable (P : C.Probe d)

theorem weight_iff (s : A (B.P x).I) :
    B.weightRow x s (B.characterValues x P.test.val) = 0 ↔
      ∀ j, B.weightRow x s (C.column d j) = 0 := by
  constructor
  · obtain ⟨ε,he⟩ := signRow_eq B x s
    rw [← he]
    exact P.detects ε
  intro h
  exact ((C.basis d).detects (B.weightRow x s)).mpr h P.test

open private weight_zero from Langlands.Endoscopy.Classification.CharacterLevels

theorem distribution_iff (s : A (B.P x).I) :
    B.S.distribution (B.P x) (B.packet x) (s + (B.P x).sArthur) P.test.val = 0 ↔
      ∀ f : B.S.Test (B.P x).group, B.S.OnComponent d f →
        B.S.distribution (B.P x) (B.packet x) (s + (B.P x).sArthur) f = 0 := by
  constructor
  · intro h f hf
    exact (weight_zero s f).mpr (((C.basis d).detects (B.weightRow x s)).mpr
      ((P.weight_iff s).mp ((weight_zero s _).mp h)) ⟨f,hf⟩)
  exact fun h => h _ P.test.property

end Probe

theorem orthogonal_iff_probes (P : ∀ d, C.Probe d) : C.Orthogonal ↔
    ∀ s : A (B.P x).I, (s = 0 ∨ ∃ l, s = e l) →
      B.weightRow x s (B.characterValues x (P ((B.P x).family.det s + 1)).test.val) = 0 := by
  exact ⟨fun h s hs => ((P _).weight_iff s).mpr (h s hs),
    fun h s hs => ((P _).weight_iff s).mp (h s hs)⟩

end CharacterLevel
end Langlands.Endoscopy.Classification.PacketTable
