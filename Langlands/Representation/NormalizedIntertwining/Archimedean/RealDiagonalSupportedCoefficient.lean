import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountPieces
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorBlockTranslation

/-! # Supported basis vectors in a block coefficient inclusion -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear LeviTensor TranslationFrame
open scoped TensorProduct Matrix.Norms.Operator Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} {i j : Fin B.length}
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ
open Module
open private TranslationSplit.extendBasis from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationTensorInclusion
open private indexOrderEmbedding levi_restricts diagonalPart_eq diagonalPart_projector diag_projector frame_compact from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorBlockTranslation

private theorem pullback_subset {p : ℕ} (S : TranslationSubset N p)
    (h : ∀ a ∈ S.val, B.coordinateBlock a = i) :
    ∃ T : TranslationSubset (B.size i) p, ∀ x, x ∈ S.val ↔ ∃ k ∈ T.val, B.index i k = x := by
  let e : Fin (B.size i) ↪ Fin N := ⟨B.index i, (indexOrderEmbedding B i).injective⟩
  let t := S.val.preimage e e.injective.injOn
  have he : t.map e = S.val := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact Finset.mem_preimage.mp hk
    · intro hx
      obtain ⟨⟨j,k⟩,rfl⟩ := B.indexEquiv.surjective x
      have hj : j = i := by
        have hh := h _ hx
        change B.coordinateBlock (B.index j k) = i at hh
        rwa [coordinateBlock_index] at hh
      subst j
      exact ⟨k,Finset.mem_preimage.mpr hx,rfl⟩
  refine ⟨⟨t,by change t.card = p; rw [← Finset.card_map (f := e),he]; exact S.property⟩,fun x => ?_⟩
  exact (congrArg (fun s => x ∈ s) he.symm).to_iff.trans Finset.mem_map

private theorem supported_join {p q : ℕ} (hij : i < j) (S : TranslationSubset N (p+q))
    (hs : (q = 0 ∧ ∀ x ∈ S.val, B.coordinateBlock x = i) ∨
      (p = 0 ∧ ∀ x ∈ S.val, B.coordinateBlock x = j)) :
    ∃ (T : TranslationSubset (B.size i) p) (U : TranslationSubset (B.size j) q),
      (translationBlockSplit hij).join T U = S := by
  rcases hs with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain ⟨T,hT⟩ := pullback_subset S h
    refine ⟨T,⟨∅,rfl⟩,Subtype.ext ?_⟩
    ext x
    rw [TranslationSplit.mem_join,hT]
    simp only [Finset.notMem_empty, false_and,exists_false,or_false]
    rfl
  · obtain ⟨T,hT⟩ := pullback_subset S h
    refine ⟨⟨∅,rfl⟩,⟨T.val, T.property.trans (Nat.zero_add q)⟩,Subtype.ext ?_⟩
    ext x
    rw [TranslationSplit.mem_join,hT]
    simp only [Finset.notMem_empty, false_and,exists_false,false_or]
    rfl

variable (u : TranslationFrame N) (v : TranslationFrame (B.size i)) (w : TranslationFrame (B.size j))
  (p q m : ℕ)

private theorem frame_basis (hij : i < j) (a : TranslationTensorIndex (B.size i) p m)
    (b : TranslationTensorIndex (B.size j) q m) :
    (translationBlockSplit hij).frameInclusion u v w p q m
      (realDiagonalBasis v p m a ⊗ₜ[ℂ] realDiagonalBasis w q m b) =
    realDiagonalBasis u (p+q) m ((translationBlockSplit hij).tensorIndex (a,b)) := by
  simp only [TranslationSplit.frameInclusion,realDiagonalBasis, Basis.map_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.congr_tmul,LinearEquiv.symm_apply_apply]
  rw [← Basis.tensorProduct_apply, TranslationSplit.tensorInclusion, TranslationSplit.extendBasis, Basis.constr_basis]

/-- The embedding for two ordered blocks contains each basis vector supported
on the block carrying the full exterior degree. -/
def RealDiagonalSupportedCoefficientStatement : Prop :=
  i < j → ∃ k : (v.pair p m).Space ⊗[ℂ] (w.pair q m).Space →ₗ[ℂ] (u.pair (p+q) m).Space,
    Function.Injective k ∧
    (∀ y, (u.pair (p+q) m).lieAction (realBlockDirection (realFirstProjector B)) (k y) = 0) ∧
    (∀ (a : leviCompact ℝ B) y, k (TensorProduct.map
      ((v.pair p m).groupAction (realCompactMap _ (realCompactBlock a i)))
      ((w.pair q m).groupAction (realCompactMap _ (realCompactBlock a j))) y) =
        (u.pair (p+q) m).groupAction (realCompactLeviMap B a) (k y)) ∧
    (∀ (a : Mat) y, k (leviTensorSum ((v.pair p m).lieAction (realBlockDirection (diagBlock B a i)))
      ((w.pair q m).lieAction (realBlockDirection (diagBlock B a j))) y) =
        (u.pair (p+q) m).lieAction (realBlockDirection (realDiagonalPart B a)) (k y)) ∧
    ∀ x : TranslationTensorIndex N (p+q) m,
      ((q = 0 ∧ RealDiagonalSupported B i (Prod.fst ∘ x) ∧ RealDiagonalSupported B i (Prod.snd ∘ x)) ∨
       (p = 0 ∧ RealDiagonalSupported B j (Prod.fst ∘ x) ∧ RealDiagonalSupported B j (Prod.snd ∘ x))) →
      realDiagonalBasis u (p+q) m x ∈ LinearMap.range k

theorem realDiagonalSupportedCoefficient :
    RealDiagonalSupportedCoefficientStatement (i := i) (j := j) u v w p q m := by
  intro hij
  let d := translationBlockSplit hij
  let f := d.frameInclusion u v w p q m
  have hd (a : Mat) (x) : f (leviTensorSum (v.derivative p m (diagBlock B a i))
      (w.derivative q m (diagBlock B a j)) x) = u.derivative (p+q) m (realDiagonalPart B a) (f x) := by
    refine d.realTranslationFrameDerivative u v w p q m _ _ _ ?_ x
    intro t
    rw [diagonalPart_eq, expCurve_blockLieMatrix]
    exact levi_restricts hij (fun k => expCurve ℝ (diagBlock B a k) t)
  refine ⟨f, d.frameInclusion_injective u v w p q m, ?_, ?_, hd, ?_⟩
  · intro y
    have he := hd (realFirstProjector B) y
    rw [diagonalPart_projector, diag_projector, diag_projector] at he
    have hz {n : ℕ} (a : TranslationFrame n) (r : ℕ) (z : ℝ) :
        a.derivative r m (Matrix.diagonal (fun _ => z)) = 0 := LinearMap.ext (a.derivative_scalar r m z)
    rw [hz, hz] at he
    change u.derivative (p+q) m (realFirstProjector B) (f y) = 0
    simpa only [leviTensorSum, LinearMap.rTensor_zero, LinearMap.lTensor_zero, add_zero,
      LinearMap.zero_apply, map_zero] using he.symm
  · intro k y
    rw [frame_compact v p m, frame_compact w q m,
      show realCompactLeviMap B k = realCompactMap N (compactLeviInclusion B k) from rfl,
      frame_compact u (p+q) m]
    have hK := d.realTranslationFrame u v w p q m (B.leviEmbedding ℝ k.val)
      (k.val i) (k.val j) (levi_restricts hij k.val)
    exact hK y
  · intro x hx
    have hs (g : TranslationSubset N (p+q) × TranslationSubset N (p+q) → TranslationSubset N (p+q))
        (hg : g = Prod.fst ∨ g = Prod.snd) (a : Fin m) :
        ∃ (T : TranslationSubset (B.size i) p) (U : TranslationSubset (B.size j) q),
          d.join T U = g (x a) := by
      apply supported_join hij
      rcases hx with ⟨h,h₁,h₂⟩ | ⟨h,h₁,h₂⟩
      · left; refine ⟨h,?_⟩
        rcases hg with rfl | rfl
        · exact h₁ a
        · exact h₂ a
      · right; refine ⟨h,?_⟩
        rcases hg with rfl | rfl
        · exact h₁ a
        · exact h₂ a
    choose l r he using hs Prod.fst (Or.inl rfl)
    choose l' r' he' using hs Prod.snd (Or.inr rfl)
    let A := fun a => (l a,l' a)
    let C := fun a => (r a,r' a)
    have heq : d.tensorIndex (A,C) = x := funext fun a => Prod.ext (he a) (he' a)
    refine ⟨realDiagonalBasis v p m A ⊗ₜ[ℂ] realDiagonalBasis w q m C,?_⟩
    exact (frame_basis u v w p q m hij A C).trans (congrArg (realDiagonalBasis u (p+q) m) heq)

#check RealDiagonalSupportedCoefficientStatement
end Langlands.NormalizedIntertwining.Archimedean
