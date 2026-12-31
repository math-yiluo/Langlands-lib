import Langlands.GroupScheme.KottwitzKillingAssemblyStatement
import Langlands.GroupScheme.TraceZeroBracketSpan
import Mathlib.LinearAlgebra.Pi

/-! # Finite sums of comparisons on commuting Lie factors -/

noncomputable section
universe u
namespace Langlands.GroupScheme.KottwitzHilbert
variable {K : Type u} [Field K]

/-- An orthogonal sum of a finite family of trace decompositions, allowing
both the dimensions and the two underlying spaces to vary with the index. -/
theorem TraceDecomposition.pi {ι : Type u} [Fintype ι] {X Y : ι → Type u}
    [∀ t, AddCommGroup (X t)] [∀ t, Module K (X t)]
    [∀ t, AddCommGroup (Y t)] [∀ t, Module K (Y t)]
    {r : ι → ℕ} {f : ∀ t, X t → K} {g : ∀ t, Y t → K}
    (h : ∀ t, TraceDecomposition (r t) (f t) (g t)) :
    TraceDecomposition (∑ t, r t) (fun x : ∀ t, X t => ∑ t, f t (x t))
      (fun y : ∀ t, Y t => ∑ t, g t (y t)) := by
  revert X Y r
  refine Fintype.induction_empty_option (P := fun ι _ =>
    ∀ {X Y : ι → Type u} [∀ t, AddCommGroup (X t)] [∀ t, Module K (X t)]
      [∀ t, AddCommGroup (Y t)] [∀ t, Module K (Y t)]
      {r : ι → ℕ} {f : ∀ t, X t → K} {g : ∀ t, Y t → K},
      (∀ t, TraceDecomposition (r t) (f t) (g t)) →
      TraceDecomposition (∑ t, r t) (fun x : ∀ t, X t => ∑ t, f t (x t))
        (fun y : ∀ t, Y t => ∑ t, g t (y t))) ?_ ?_ ?_ ι
  · intro α β _ e ih X Y _ _ _ _ r f g h
    let := Fintype.ofEquiv β e.symm
    have h' := ih (X := fun t => X (e t)) (Y := fun t => Y (e t))
      (r := r ∘ e) (f := fun t => f (e t)) (g := fun t => g (e t)) (fun t => h (e t))
    have he := h'.change (LinearEquiv.piCongrLeft K X e).symm (LinearEquiv.piCongrLeft K Y e).symm
    have sum_eq (p : β → K) : (∑ t, p (e t)) = ∑ t, p t :=
      Equiv.sum_comp e p
    change TraceDecomposition (∑ t, r (e t)) (fun x : ∀ t, X t => ∑ t, f (e t) (x (e t)))
      (fun y : ∀ t, Y t => ∑ t, g (e t) (y (e t))) at he
    rw [Equiv.sum_comp e r] at he
    rw [show (fun x : ∀ t, X t => ∑ t, f (e t) (x (e t))) = (fun x => ∑ t, f t (x t)) from
      funext fun x => sum_eq (fun t => f t (x t)),
      show (fun y : ∀ t, Y t => ∑ t, g (e t) (y (e t))) = (fun y => ∑ t, g t (y t)) from
      funext fun y => sum_eq (fun t => g t (y t))] at he
    exact he
  · intro X Y _ _ _ _ r f g _
    simp only [Fintype.sum_empty]
    exact (TraceDecomposition.same (fun _ : ∀ t, X t => (0 : K))).change
      (LinearEquiv.refl K _) (LinearEquiv.ofSubsingleton _ _)
  · intro α _ ih X Y _ _ _ _ r f g h
    have h' := ih (X := fun t => X (some t)) (Y := fun t => Y (some t))
      (r := fun t => r (some t)) (f := fun t => f (some t)) (g := fun t => g (some t))
      (fun t => h (some t))
    simp only [Fintype.sum_option]
    exact ((h none).sum h').change (LinearEquiv.piOptionEquivProd K (M := X))
      (LinearEquiv.piOptionEquivProd K (M := Y))

variable {A : Type u} [LieRing A] [LieAlgebra K A]

/-- A vector in the bracket span pairs trivially with the centralizer. -/
theorem killing_eq_zero_of_mem_bracket_span {V : Type u} (i : V → A) {x z : A}
    (hx : x ∈ Submodule.span K {⁅i u, i w⁆ | (u : V) (w : V)})
    (hz : ∀ v, ⁅i v, z⁆ = 0) : killingForm K A x z = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, w, rfl⟩ := hy
    rw [killingForm, LieModule.traceForm_apply_lie_apply, hz, map_zero]
  | zero => simp
  | add _ _ _ _ hu hw => simp [hu, hw]
  | smul _ _ _ hu => simp [hu]

/-- Diagonal evaluation of the ambient Killing form on a centralizing vector
plus a sum of vectors from mutually commuting perfect factors. -/
theorem killing_sum_eq {ι : Type u} [Fintype ι] {X : ι → Type u}
    [∀ t, AddCommGroup (X t)] [∀ t, Module K (X t)]
    (i : ∀ t, X t →ₗ[K] A) (z : A)
    (hp : ∀ t x, i t x ∈ Submodule.span K {⁅i t u, i t w⁆ | (u : X t) (w : X t)})
    (hz : ∀ t x, ⁅i t x, z⁆ = 0) (hc : ∀ t s, t ≠ s → ∀ x y, ⁅i t x, i s y⁆ = 0)
    (x : ∀ t, X t) :
    killingForm K A (z + ∑ t, i t (x t)) (z + ∑ t, i t (x t)) =
      killingForm K A z z + ∑ t, killingForm K A (i t (x t)) (i t (x t)) := by
  have hz' : ∀ t, killingForm K A (i t (x t)) z = 0 := fun t =>
    killing_eq_zero_of_mem_bracket_span (i t) (hp t _) (hz t)
  have hz'' : ∀ t, killingForm K A z (i t (x t)) = 0 := fun t =>
    (LieModule.traceForm_comm K A A _ _).trans (hz' t)
  simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, hz', hz'',
    Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ => Finset.sum_eq_single_of_mem t (Finset.mem_univ _) ?_
  intro s _ hst
  exact killing_eq_zero_of_mem_bracket_span (i s) (hp s _) (fun v => hc s t hst v _)

end Langlands.GroupScheme.KottwitzHilbert

namespace Langlands.GroupScheme
open KottwitzHilbert

theorem kottwitzKillingAssembly : KottwitzKillingAssemblyStatement := by
  intro K A C Z _ _ _ _ _ _ _ _ _ ι _ X Y _ _ _ _ a b i j r hab h hi hj hai hbj hii hjj
  have hz := TraceDecomposition.same (fun z => killingForm K A (a z) (a z))
  have hd := hz.sum (TraceDecomposition.pi h)
  rw [zero_add] at hd
  simp only [killing_sum_eq i (a _) hi (fun t x => hai t x _) hii,
    killing_sum_eq j (b _) hj (fun t y => hbj t y _) hjj, ← hab]
  exact hd

end Langlands.GroupScheme
