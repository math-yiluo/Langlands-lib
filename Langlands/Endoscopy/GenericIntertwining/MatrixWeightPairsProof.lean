import Langlands.Endoscopy.GenericIntertwining.MatrixWeightPairs
import Langlands.Endoscopy.GenericIntertwining.OppositeRootMatricesProof

/-! # Restriction and duality of matrix weight spaces -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open OppositeRoot WeilDeligneRepresentation.LinearAlgebra
open scoped Matrix Classical

universe t u v

namespace MatrixWeight

variable {T : Type t} [AddCommGroup T] {n : ℕ} {G : Type u} [Group G] {ν : G →* ℂˣ}
    {A : WeilDeligneRepresentation.{0,u,v} ℂ G ν} {R : A →ₗ[ℂ] Mat n} {ξ : Fin n → T}
    {β : T} {U : (Mat n)ˣ} {b : Bool}

/-- Intertwining the diagonal projections onto the blocks also controls
which entries of the inverse can be nonzero. -/
theorem Blocks.inv (hu : Blocks ξ b U.val) : Blocks ξ b (U⁻¹).val := by
  let σ (t : T) := if b then -t else t
  let D (t : T) : Mat n := Matrix.diagonal fun i => if ξ i = t then 1 else 0
  have hi (t : T) : σ (σ t) = t := by cases b <;> simp [σ]
  have hs : Function.Injective σ := Function.Involutive.injective hi
  have h (t : T) : U.val * D t = D (σ t) * U.val := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases e : U.val i j = 0
    · simp [e]
    have he : ξ i = σ (ξ j) := hu i j e
    rw [he, hs.eq_iff]
    split <;> simp
  have hv (t : T) : (U⁻¹).val * D t = D (σ t) * (U⁻¹).val := by
    have z := h (σ t)
    rw [hi] at z
    rw [← mul_one ((U⁻¹).val * D t), ← U.mul_inv, ← mul_assoc,
      mul_assoc (U⁻¹).val (D t), ← z, ← mul_assoc, U.inv_mul, one_mul]
  intro i j hij
  have he := congrArg (fun X : Mat n => X i j) (hv (ξ j))
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, ite_true, mul_one] at he
  change ξ i = σ (ξ j)
  by_contra hh
  exact hij (by simpa [hh] using he)

private theorem mul_nonzero {X Y : Mat n} {i j : Fin n} (h : (X * Y) i j ≠ 0) :
    ∃ r, X i r ≠ 0 ∧ Y r j ≠ 0 := by
  by_contra! hn
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases he : X i r = 0
  · rw [he,zero_mul]
  · rw [hn r he,mul_zero]

theorem Supported.act {X : Mat n} (hx : Supported ξ β X) (hu : Blocks ξ b U.val) :
    Supported ξ β (OppositeRoot.act U b X) := by
  intro i j hij
  unfold OppositeRoot.act at hij
  obtain ⟨l,h1,h2⟩ := mul_nonzero hij
  obtain ⟨r,h3,h4⟩ := mul_nonzero h1
  have e := hu.inv l j h2
  rw [hu i r h3]
  cases b
  · simp only [Bool.false_eq_true, ite_false] at e ⊢
    rw [← e]
    exact hx r l h4
  · simp only [ite_true] at e ⊢
    have hh : X l r ≠ 0 := by simpa using h4
    rw [← hx l r hh, e]
    abel

theorem Supported.comm {X N : Mat n} (hx : Supported ξ β X) (hn : Blocks ξ false N) :
    Supported ξ β (N * X - X * N) := by
  intro i j hij
  by_cases h : (N * X) i j = 0
  · have h' : (X * N) i j ≠ 0 := fun hz => hij (by simp [h, hz])
    obtain ⟨r,hr,he⟩ := mul_nonzero h'
    rw [← (show ξ r = ξ j from hn r j he)]
    exact hx i r hr
  · obtain ⟨r,he,hr⟩ := mul_nonzero h
    rw [show ξ i = ξ r from hn i r he]
    exact hx r j hr

theorem Supported.star {X : Mat n} (hx : Supported ξ β X) : Supported ξ (-β) Xᴴ := by
  intro i j hij
  have he : X j i ≠ 0 := by simpa using hij
  rw [← hx j i he, neg_sub]

theorem Adjoint.stable (h : Adjoint A R ξ) (β : T) : IsStable A (space R ξ β) := by
  constructor
  · intro g x hx
    obtain ⟨U,b,hu,hg⟩ := h.group g
    change Supported ξ β (R (A.representation g x))
    rw [hg]
    exact Supported.act hx hu
  · intro x hx
    obtain ⟨N,hn,hm⟩ := h.mono
    change Supported ξ β (R (A.monodromy x))
    rw [hm]
    exact Supported.comm hx hn

/-- The matrix coordinates of the restricted pair. -/
def Adjoint.read (h : Adjoint A R ξ) (β : T) : subpair (space R ξ β) (h.stable β) →ₗ[ℂ] Mat n :=
  R.comp (space R ξ β).subtype

theorem Adjoint.read_inj (h : Adjoint A R ξ) (β : T) : Function.Injective (h.read β) :=
  h.injective.comp (space R ξ β).subtype_injective

private theorem range_star (h : Adjoint A R ξ) {X : Mat n} (hx : X ∈ LinearMap.range (h.read β)) :
    Xᴴ ∈ LinearMap.range (h.read (-β)) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,hy⟩ := h.star x.val
  have hmem : y ∈ space R ξ (-β) := by
    change Supported ξ (-β) (R y)
    rw [hy]
    exact Supported.star x.property
  exact ⟨⟨y,hmem⟩,hy⟩

theorem Adjoint.dual (h : Adjoint A R ξ) (β : T) :
    Nonempty (WeilDeligneRepresentation.Equiv (subpair (space R ξ β) (h.stable β)).dual
      (subpair (space R ξ (-β)) (h.stable (-β)))) := by
  refine oppositeRootMatrices _ _ (h.read β) (h.read (-β)) (h.read_inj β) (h.read_inj (-β)) ?_ ?_ ?_
  · intro X
    refine ⟨range_star h, fun hx => ?_⟩
    let q : T → Set (Mat n) := fun t => (LinearMap.range (h.read t) : Set (Mat n))
    have he : Xᴴᴴ ∈ q (- -β) := range_star h hx
    rw [neg_neg, Matrix.conjTranspose_conjTranspose] at he
    exact he
  · intro g
    obtain ⟨U,b,_,hg⟩ := h.group g
    exact ⟨U,b,fun x => hg x.val,fun y => hg y.val⟩
  · obtain ⟨N,_,hn⟩ := h.mono
    exact ⟨N,fun x => hn x.val,fun y => hn y.val⟩

end MatrixWeight

open MatrixWeight

theorem matrixWeightPairs : MatrixWeightPairsStatement.{t,u,v} := by
  intro T _ n G _ _ ν A ha R ξ h
  exact ⟨h.stable,fun β => FiniteRepresentation.isContinuous_subrepresentation ha
    (stableRep (space R ξ β) (h.stable β)),h.dual⟩

end Langlands.Endoscopy.GenericIntertwining
