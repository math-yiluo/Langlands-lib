import Langlands.Endoscopy.Weighted.LeviRootDiagram
import Langlands.Endoscopy.Weighted.FixedLeviRow
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Integral coordinates on the fixed Levi flats -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Classical Module Nonstandard InvariantFrame GMFamily
open scoped RealInnerProductSpace

universe x y
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
  {M : Set D.I} (h : InvariantCut σ M)

theorem fixedSpaces_sup (A B : h.Interval) :
    (h.fixedSpaces e).flat (A ⊔ B) = (h.fixedSpaces e).flat A ⊓ (h.fixedSpaces e).flat B := by
  exact (congrArg (fun U : Submodule ℝ V => U.comap (ambient e σ).subtype)
    (h.flat_sup e A B)).trans (Submodule.comap_inf _ _ _)

variable [FiniteDimensional ℝ V]

namespace Characters
variable (ρ : Γ →* D.datum.Aut) (S : Set D.I)

private def weight (x : D.X) : inside e ρ S :=
  let f : inside e ρ S →ₗ[ℝ] ℝ :=
    { toFun := fun v => e v.val.val (ratMap D.X x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  (InnerProductSpace.toDual ℝ (inside e ρ S)).symm f.toContinuousLinearMap

private theorem inner_weight (x : D.X) (v : inside e ρ S) :
    ⟪weight e ρ S x, v⟫ = e v.val.val (ratMap D.X x) :=
  InnerProductSpace.toDual_symm_apply

/-- The absolute character as a vector of the fixed Levi flat. -/
def restrict : D.X →ₗ[ℤ] inside e ρ S :=
  AddMonoidHom.toIntLinearMap {
    toFun := weight e ρ S
    map_zero' := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_weight, map_zero, map_zero, inner_zero_left]
    map_add' := by
      intro x y
      apply ext_inner_right ℝ
      intro v
      rw [inner_add_left, inner_weight, inner_weight, inner_weight, map_add, map_add] }

abbrev lattice := LinearMap.range (restrict e ρ S)

abbrev image (x : D.X) : lattice e ρ S := (restrict e ρ S).rangeRestrict x

theorem inner_image (x : D.X) (v : inside e ρ S) :
    ⟪(image e ρ S x).val, v⟫ = e v.val.val (ratMap D.X x) := inner_weight e ρ S x v

/-- Every integral functional on the restricted lattice is represented by a
cocharacter in the same flat. -/
theorem dual (z : lattice e ρ S →ₗ[ℤ] ℤ) :
    ∃ v : inside e ρ S, ∀ a : lattice e ρ S, ⟪a.val, v⟫ = (z a : ℝ) := by
  obtain ⟨y, hy⟩ := D.datum.flip.toPerfPair.surjective (z.comp (restrict e ρ S).rangeRestrict)
  have eval (x : D.X) : e (vector e y) (ratMap D.X x) = (z (image e ρ S x) : ℝ) := by
    rw [eval_vector]
    exact congrArg (fun u : ℤ => (u : ℝ)) (DFunLike.congr_fun hy x)
  have hv : vector e y ∈ fixedFlat e ρ S := by
    constructor
    · rintro _ ⟨i, hi, rfl⟩
      have hz : image e ρ S (D.datum.root i) = 0 := by
        apply Subtype.ext
        apply ext_inner_right ℝ
        intro v
        rw [inner_image, Submodule.coe_zero, inner_zero_left]
        exact (show v.val.val ∈ fixedFlat e ρ S from v.property).1 _ ⟨i, hi, rfl⟩
      rw [Function.comp_apply, eval, hz, map_zero, Int.cast_zero]
    · intro g x
      induction x using TensorProduct.inductionOn with
      | tmul a x =>
        rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
        change a • e (vector e y) (ratMap D.X ((ρ g).weightEquiv x)) =
          a • e (vector e y) (ratMap D.X x)
        have he : image e ρ S ((ρ g).weightEquiv x) = image e ρ S x := by
          apply Subtype.ext
          apply ext_inner_right ℝ
          intro v
          rw [inner_image, inner_image]
          exact v.val.property.2 g (ratMap D.X x)
        rw [eval, eval, he]
      | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  let v : inside e ρ S := ⟨⟨vector e y, ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩⟩, hv⟩
  refine ⟨v, fun a => ?_⟩
  obtain ⟨x, hx⟩ := (restrict e ρ S).surjective_rangeRestrict a
  rw [← hx]
  exact (inner_image e ρ S x v).trans (eval x)

/-- Choose a finite integral basis of the image of the absolute lattice. -/
def basis : Σ n, Basis (Fin n) ℤ (lattice e ρ S) :=
  letI : IsTorsionFree ℤ (inside e ρ S) := IsTorsionFree.trans ℝ
  Module.basisOfFiniteTypeTorsionFree'

variable {ρ S} {I : Type} [Fintype I] (b : Basis I ℤ (lattice e ρ S))

/-- Real linear combinations of the integral basis in the fixed ambient space. -/
def combine : (I → ℝ) →ₗ[ℝ] ambient e ρ where
  toFun c := ∑ i, c i • (b i).val.val
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

theorem combine_repr (a : lattice e ρ S) :
    combine e b (fun i => (b.repr a i : ℝ)) = a.val.val := by
  have ha := congrArg (fun z : lattice e ρ S => z.val.val) (b.sum_repr a)
  change ∑ i, (b.repr a i : ℝ) • (b i).val.val = a.val.val
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_smul_of_tower,
    Int.cast_smul_eq_zsmul] using ha

theorem combine_injective : Function.Injective (combine e b) := by
  intro c d he
  funext i
  obtain ⟨v, hv⟩ := dual e ρ S (b.coord i)
  have h (a : I → ℝ) : ⟪combine e b a, v.val⟫ = a i := by
    change ⟪∑ j, a j • (b j).val.val, v.val⟫ = _
    rw [sum_inner]
    have hval (j : I) : ⟪(b j).val.val, v.val⟫ = ((b.coord i) (b j) : ℝ) := hv _
    simp only [real_inner_smul_left, hval]
    simp [Basis.coord_apply, Finsupp.single_apply]
  rw [← h c, he, h]

theorem projected (i : D.I) :
    restrictedRoot (inside e ρ S) (relativeRoot e ρ i) = (image e ρ S (D.datum.root i)).val := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_image]
  change ⟪(restrictedRoot (inside e ρ S) (relativeRoot e ρ i) : ambient e ρ), v.val⟫ = _
  rw [inner_restrictedRoot v.property, inner_relativeRoot]

/-- Coordinates of the projected root, extended by zero off the lattice. -/
def label (r : ambient e ρ) : I → ℤ :=
  if h : restrictedRoot (inside e ρ S) r ∈ lattice e ρ S then
    b.repr ⟨_, h⟩ else 0

omit [Fintype I] in
theorem label_relativeRoot (i : D.I) :
    label e b (relativeRoot e ρ i) = b.repr (image e ρ S (D.datum.root i)) := by
  simp only [label, projected e, dite_eq_left (image e ρ S (D.datum.root i)).property]

end Characters

open Characters

/-- Integral coordinates for the full interval of fixed Levi spaces. -/
def rootCoordinates {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
    (hr : IsRootSet (relativeRoots e σ Set.univ)) : LeviRootCoordinates (h.fixedSpaces e) I where
  row := h.row e ⊤ hr
  joins := h.fixedSpaces_sup e
  χ := label e b
  vector := combine e b
  faithful := combine_injective e b
  restrict := by
    intro r hr'
    obtain ⟨i, _, rfl⟩ := (mem_relativeRoots e (S := Set.univ)).mp hr'
    change combine e b (fun j => (label e b (relativeRoot e σ i) j : ℝ)) =
      (restrictedRoot (inside e σ M) (relativeRoot e σ i) : ambient e σ)
    rw [label_relativeRoot, projected e, combine_repr]

end Langlands.Endoscopy.Weighted.InvariantCut
