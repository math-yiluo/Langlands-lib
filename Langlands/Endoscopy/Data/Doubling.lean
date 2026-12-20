import Langlands.Endoscopy.Data.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Realizing a matrix involution by exchanging two summands -/

noncomputable section

namespace Langlands.Endoscopy.Data.Doubling

open Parameter Generic Matrix

variable {n : ℕ}

/-- A block matrix in the `Fin (n+n)` indexing convention of `ComplexGL`. -/
def blocks (a b c d : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n+n)) (Fin (n+n)) ℂ :=
  reindexRingEquiv ℂ finSumFinEquiv (fromBlocks a b c d)

theorem blocks_mul (a b c d e f g h : Matrix (Fin n) (Fin n) ℂ) :
    blocks a b c d * blocks e f g h =
      blocks (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  rw [blocks, blocks, ← map_mul, fromBlocks_multiply]
  rfl

theorem blocks_one : blocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 1 = 1 := by
  rw [blocks, fromBlocks_one, map_one]

/-- The block diagonal embedding of a product. -/
def pair : ComplexGL n × ComplexGL n →* ComplexGL (n+n) where
  toFun p := ⟨blocks p.1.val 0 0 p.2.val, blocks (p.1⁻¹).val 0 0 (p.2⁻¹).val,
    by simp [blocks_mul, blocks_one], by simp [blocks_mul, blocks_one]⟩
  map_one' := Units.ext blocks_one
  map_mul' x y := by
    apply Units.ext
    change blocks (x.1 * y.1).val 0 0 (x.2 * y.2).val =
      blocks x.1.val 0 0 x.2.val * blocks y.1.val 0 0 y.2.val
    simp [blocks_mul]

theorem pair_val (x y : ComplexGL n) : (pair (x,y)).val = blocks x.val 0 0 y.val := rfl

theorem pair_injective : Function.Injective (pair (n := n)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have he := congrArg Units.val h
  rw [pair_val, pair_val, blocks, blocks, (reindexRingEquiv ℂ finSumFinEquiv).injective.eq_iff,
    fromBlocks_inj] at he
  exact Prod.ext (Units.ext he.1) (Units.ext he.2.2.2)

private theorem continuous_diag {X : Type*} [TopologicalSpace X]
    {x y : X → Matrix (Fin n) (Fin n) ℂ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => blocks (x t) 0 0 (y t)) := by
  refine continuous_matrix fun i j => ?_
  change Continuous fun t => fromBlocks (x t) 0 0 (y t)
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
  · exact hx.matrix_elem _ _
  · exact continuous_const
  · exact continuous_const
  · exact hy.matrix_elem _ _

theorem continuous_pair : Continuous (pair (n := n)) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_diag (Units.continuous_val.comp continuous_fst)
      (Units.continuous_val.comp continuous_snd),
    continuous_diag (Units.continuous_val.comp continuous_fst.inv)
      (Units.continuous_val.comp continuous_snd.inv)⟩

/-- The block interchange. -/
def swap (n : ℕ) : ComplexGL (n+n) :=
  ⟨blocks 0 1 1 0, blocks 0 1 1 0, by simp [blocks_mul, blocks_one],
    by simp [blocks_mul, blocks_one]⟩

theorem swap_inv : (swap n)⁻¹ = swap n := rfl

theorem swap_conj (x y : ComplexGL n) : swap n * pair (x,y) * (swap n)⁻¹ = pair (y,x) := by
  apply Units.ext
  simp only [swap_inv, Units.val_mul, pair_val]
  simp [swap, blocks_mul]

/-- The faithful doubled representation associated to an automorphism. -/
def graph (θ : ComplexGL n ≃* ComplexGL n) : ComplexGL n →* ComplexGL (n+n) :=
  pair.comp ((MonoidHom.id _).prod θ.toMonoidHom)

theorem graph_injective (θ : ComplexGL n ≃* ComplexGL n) : Function.Injective (graph θ) :=
  fun _ _ h => congrArg Prod.fst (pair_injective h)

theorem continuous_graph {θ : ComplexGL n ≃* ComplexGL n} (hc : Continuous θ) :
    Continuous (graph θ) := continuous_pair.comp (continuous_id.prodMk hc)

theorem graph_conj {θ : ComplexGL n ≃* ComplexGL n} (hi : Function.Involutive θ)
    (x : ComplexGL n) : swap n * graph θ x * (swap n)⁻¹ = graph θ (θ x) := by
  change swap n * pair (x, θ x) * (swap n)⁻¹ = pair (θ x, θ (θ x))
  rw [swap_conj, hi x]

variable {W : Type*} [Group W] (L : MatrixLGroup W) (θ : ComplexGL L.n ≃* ComplexGL L.n)

/-- Keep the projection to `W` and double the matrix representation. -/
def extension : Subgroup (ComplexGL (L.n+L.n) × W) :=
  L.group.map ((graph θ).prodMap (MonoidHom.id _))

theorem mem_extension (g : ComplexGL (L.n+L.n)) (w : W) :
    (g,w) ∈ extension L θ ↔ ∃ x, (x,w) ∈ L.group ∧ graph θ x = g := by
  constructor
  · rintro ⟨⟨x,v⟩,hx,h⟩
    change (graph θ x, v) = (g,w) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(x,w),hx,rfl⟩

variable (hc : Continuous θ) (hi : Function.Involutive θ)
    (hs : ∀ x ∈ L.group, (θ x.1, x.2) ∈ L.group)

include hi hs in
theorem conj_mem (x : ComplexGL (L.n+L.n) × W) (hx : x ∈ extension L θ) :
    (swap L.n,(1 : W)) * x * (swap L.n,(1 : W))⁻¹ ∈ extension L θ := by
  obtain ⟨g,w⟩ := x
  obtain ⟨y,hy,rfl⟩ := (mem_extension L θ g w).mp hx
  change (swap L.n * graph θ y * (swap L.n)⁻¹, 1 * w * 1⁻¹) ∈ extension L θ
  rw [one_mul, inv_one, mul_one, mem_extension]
  exact ⟨θ y, hs (y,w) hy, (graph_conj hi y).symm⟩

/-- An involution preserving the extension, implemented by a matrix in twice the dimension. -/
def double : TwistedMatrixLGroup W where
  n := L.n + L.n
  group := extension L θ
  connected := by
    have he : (fun g => (g, (1 : W))) ⁻¹' (extension L θ : Set _) =
        graph θ '' (L.dual : Set _) := by
      ext g
      exact mem_extension L θ g 1
    rw [he]
    exact L.connected.image _ (continuous_graph hc).continuousOn
  twist := swap L.n
  twist_conj := conj_mem L θ hi hs
  twist_conj_inv := by
    have he : (swap L.n,(1 : W))⁻¹ = (swap L.n,(1 : W)) := Prod.ext swap_inv inv_one
    intro x hx
    simpa only [he] using conj_mem L θ hi hs x hx

theorem mem_dual (x : ComplexGL (L.n+L.n)) :
    x ∈ (double L θ hc hi hs).dual ↔ ∃ y ∈ L.dual, graph θ y = x :=
  mem_extension L θ x 1

end Langlands.Endoscopy.Data.Doubling
