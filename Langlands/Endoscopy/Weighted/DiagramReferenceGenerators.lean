import Langlands.Endoscopy.Weighted.DiagramSectionChamber
import Langlands.Endoscopy.Weighted.DiagramFrameGenerators

/-! # Absolute word lengths and rank one tests on reference actions -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal WeylCup Nonstandard
open scoped Classical MatrixGroups
set_option maxHeartbeats 1500000

namespace AbsoluteWord
variable {Λ Γ J : Type} [Group Λ] [Group Γ] [Group J] [MulDistribMulAction Λ J]
  {I : Type} [Fintype I] {n : Λ → J} (u : AbsoluteWord I n)

/-- A product presentation by fixed letters with one letter per inversion.
Only the length of the product is used here. -/
def InversionLength : Prop :=
  ∃ s : I → u.G, ∀ k : u.L, ∃ l : List I, u.word k = (l.map s).prod ∧
    l.length = (Finset.univ.filter (fun b : u.o.pos => u.o.signs.neg k b = true)).card

theorem one_of_length (h : u.InversionLength) (k : u.L)
    (hk : ∀ b, u.o.signs.neg k b = false) : u.word k = 1 := by
  obtain ⟨s,h⟩ := h
  obtain ⟨l,hl,he⟩ := h k
  have e : l = [] := List.length_eq_zero_iff.mp (by simpa [hk] using he)
  rw [hl,e,List.map_nil,List.prod_nil]

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} {a : DiagramRootSymmetry C Λ}
  {M : Type} [CommGroup M] {j : M →* J} {y : a.Pos → M}

/-- All reference elements preserve the projected positive system.
An absolute word with the inversion length therefore has empty product. -/
theorem Projected.reference {u : AbsoluteWord I n} (d : u.Projected a j y)
    (L : SignedAction Γ a.orientation.signs) (h : u.InversionLength) (w : Γ) : n (L.j w) = 1 := by
  rw [← u.agrees,u.one_of_length h _ (fun b => (d.p.signs _ b).trans (L.preserves w _)),map_one]

end AbsoluteWord

namespace WeylCup.WordFrame
open Matrix.SpecialLinearGroup
variable {Λ J K : Type} [Group Λ] [Group J] [MulDistribMulAction Λ J] [Field K]

/-- Semilinearity on the two root subgroups of an absolute simple root. -/
def OnRootGroups (e : SL(2,K) →* J) (h : Λ) (τ : K →+* K) : Prop :=
  ∀ (i j : Fin 2) (hij : i ≠ j) (t : K),
    h • e (transvection hij t) = e (transvection hij (τ t))

namespace OnRootGroups
variable {e : SL(2,K) →* J} {h : Λ} {τ : K →+* K} (d : OnRootGroups e h τ)
include d

theorem image (x : SL(2,K)) : h • e x = e (Matrix.SpecialLinearGroup.map τ x) := by
  refine Matrix.SL2.transvection_induction
    (fun g => h • e g = e (Matrix.SpecialLinearGroup.map τ g)) ?_ ?_ x
  · intro i j hij t
    rw [d i j hij t]
    apply congrArg e
    apply Subtype.ext
    change (1 : Matrix (Fin 2) (Fin 2) K) + Matrix.single i j (τ t) =
      τ.mapMatrix (1 + Matrix.single i j t)
    rw [map_add,map_one]
    congr 1
    ext r s
    simp [Matrix.single_apply,apply_ite τ]
  · intro x y hx hy
    rw [map_mul,smul_mul',hx,hy,map_mul,map_mul]

theorem diagonal (t : Kˣ) : h • e (FoldedLift.diagonal t) =
    e (FoldedLift.diagonal (Units.map τ.toMonoidHom t)) := by
  rw [d.image]
  apply congrArg e
  apply Subtype.ext
  ext i j
  change τ ((FoldedLift.diagonal t).val i j) = _
  fin_cases i <;> fin_cases j <;> simp [FoldedLift.diagonal]

end OnRootGroups

/-- In the dual group it suffices to test triviality on both root
subgroups of each rank one map in a generating family. -/
theorem trivial_of_generators {I : Type} (e : I → SL(2,K) →* J)
    (gen : Subgroup.closure (Set.range (fun x : I × SL(2,K) => e x.1 x.2)) = ⊤)
    (h : Λ) (d : ∀ i, OnRootGroups (e i) h (RingHom.id K)) (x : J) : h • x = x := by
  have hx : x ∈ Subgroup.closure (Set.range (fun x : I × SL(2,K) => e x.1 x.2)) := by
    rw [gen]
    exact Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨i,g⟩,rfl⟩ := hx
    exact (d i).image g
  | one => exact smul_one _
  | mul x y _ _ hx hy => rw [smul_mul',hx,hy]
  | inv x _ hx => rw [smul_inv',hx]

end WeylCup.WordFrame
end Langlands.Endoscopy.Weighted
