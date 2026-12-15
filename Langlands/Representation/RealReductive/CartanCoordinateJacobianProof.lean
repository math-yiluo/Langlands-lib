import Langlands.Representation.RealReductive.CartanCoordinateJacobianStatement
import Langlands.Representation.RealReductive.CartanToralFrameProof
import Langlands.Representation.RealReductive.SplitFrameJacobianProof

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

/-- The selected toral coordinates contribute precisely their own diagonal
entries to the full determinant. -/
theorem cartanCoordinateJacobian
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CartanCoordinateJacobianStatement R := by
  intro h hh B f hf L ι w P τ n a p κ μ hμ I
  have hH : R.cartanRootSpace h 0 = supp B.b (fun i => w i = 0) := by
    rw [B.space]
    congr 1
    funext i
    apply propext
    exact ⟨fun hi => by simp [w,hi], fun hi => hf (Set.mem_insert_of_mem _ (Set.mem_range_self i))
      (Set.mem_insert _ _) (hi.trans (map_zero f).symm)⟩
  obtain ⟨⟨c,s,hs,hm⟩,hpos⟩ := cartanToralFrame R h hh B κ μ hμ
  obtain ⟨C,ha,hp,hc,hdet⟩ := splitFrameJacobian ℂ L ι (Fin n) (Fin n) τ B.b w a p _ hH c
  refine ⟨C,s,ha,hp,?_⟩
  intro J T d S m hT hS hM δ r q
  have hz (j : τ) : P (c j) = 0 :=
    proj_eq_zero B.b (fun i hi => not_lt_of_ge (le_of_eq hi.symm))
      ((le_of_eq hH) (c j).property)
  have he (k : τ) (l : ι) (hk : s k = .inl l) (j : τ) :
      r (c j) (s k) = if j = k then δ (s k) else 0 := by
    rw [hk]
    change B.b.repr (T ⁅(c j : L) - P (c j), B.b l⁆) l = _
    rw [hz,sub_zero,hs k l hk j]
    split <;> simp [δ]
  have he' (j : τ) (hj : (c j : L) ∈ LieAlgebra.center ℂ L) (k : τ) :
      r (c j) (s k) = if j = k then δ (s k) else 0 := by
    cases hk : s k with
    | inl l => exact hk ▸ he k l hk j
    | inr l =>
      change m (c j) l = _
      rw [hM _ hj l,(hm k l hk).2 j]
      split <;> simp [δ]
  let M := Matrix.of fun i j : I => q (C j) i
  have hiso (k : τ) : (∀ j : Fin n ⊕ τ, j ≠ .inr k → M (.inr (.inr k)) (.inr j) = 0) ∨
      (∀ j : Fin n ⊕ τ, j ≠ .inr k → M (.inr j) (.inr (.inr k)) = 0) := by
    cases hk : s k with
    | inl l =>
      left
      rintro (j | j) hne
      · change r (C (.inr (.inl j))) (s k) = 0
        rw [hp,hk]
        change B.b.repr (T ⁅B.b (p j).val - P (B.b (p j).val), B.b l⁆) l = 0
        rw [proj_basis,ite_eq_right (not_lt_of_ge (p j).property.le),sub_zero]
        exact hpos f T hT _ (basis_mem_supp B.b (p j).property) l
      · change r (C (.inr (.inr j))) (s k) = 0
        rw [hc,he k l hk j,ite_eq_right (fun h => hne (congrArg Sum.inr h))]
    | inr l =>
      right
      have hj := (hm k l hk).1
      rintro (j | j) hne
      · change S (C (.inr (.inr k))) j = 0
        rw [hc,hS _ hj j]
      · change r (C (.inr (.inr k))) (s j) = 0
        rw [hc,he' k hj j,ite_eq_right (fun h => hne (congrArg Sum.inr h.symm))]
  have hd (k : τ) : M (.inr (.inr k)) (.inr (.inr k)) = δ (s k) := by
    change r (C (.inr (.inr k))) (s k) = _
    rw [hc]
    cases hl : s k with
    | inl l => rw [← hl,he k l hl k,ite_eq_left rfl]
    | inr l => rw [← hl,he' k (hm k l hl).1 k,ite_eq_left rfl]
  have hblock : M.toBlocks₂₂.toBlocks₁₁ = Matrix.of fun i j => S (B.b (p j).val) i := by
    ext i j
    change S (C (.inr (.inl j))) i = S _ i
    rw [hp]
  rw [hdet J M (fun _ _ => rfl) hiso,hblock]
  simp_rw [hd]
  rfl

end Langlands.RealReductive
