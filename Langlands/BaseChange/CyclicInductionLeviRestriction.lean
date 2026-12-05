import Langlands.BaseChange.CyclicInductionLeviLiftStatement
import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.RegularLeviNormRepresentative
import Langlands.BaseChange.TwistedLocalDescent.Classification

/-!
# Restriction of scalars on block Levi subgroups

For a basis `b` of `E` over `F` of length `d` and a block shape `B` of `m`, restriction of scalars
`GL_m(E) → GL_{md}(F)` carries the block diagonal element with blocks `γ_a` to the block diagonal
element of the shape `scaledBlockShape B d` with blocks `restrictionEmbedding b m_a γ_a`
(`restrictionEmbedding_leviEmbedding_scaled`). The module also records that multiplying a block
diagonal element by an element of the block unipotent radical does not change its characteristic
polynomial, that restriction of scalars respects equality of characteristic polynomials, and the
consequences for regular semisimple elements. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands

universe u v

section Index

variable {m d : ℕ}

/-- The coordinate `(a, k)` of the block `i` of `scaledBlockShape B d` is the `k`-th coordinate
over `F` of the coordinate `a` of the block `i` of `B`. -/
theorem scaledBlockShape_index (B : BlockShape m) (hd : 0 < d) (i : Fin B.length)
    (a : Fin (B.size i)) (k : Fin d) :
    (scaledBlockShape B d hd).index i (finProdFinEquiv (a, k)) =
      finProdFinEquiv (B.index i a, k) := by
  apply Fin.ext
  change ((finSigmaFinEquiv (n := fun j => B.size j * d) ⟨i, finProdFinEquiv (a, k)⟩ :
      Fin (∑ j, B.size j * d)) : ℕ) =
    k.val + d * ((finSigmaFinEquiv (n := B.size) ⟨i, a⟩ : Fin (∑ j, B.size j)) : ℕ)
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, finProdFinEquiv_apply_val,
    ← Finset.sum_mul]
  ring

end Index

section Restriction

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d : ℕ}

/-- The entries of the restriction of scalars of `g` in the coordinates `finProdFinEquiv`. -/
theorem restrictionEmbedding_apply_finProd (b : Module.Basis (Fin d) F E) {m : ℕ}
    (g : GeneralLinear m E) (i j : Fin m) (k l : Fin d) :
    (restrictionEmbedding b m g).val (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      (Algebra.leftMulMatrix b (g.val i j)) k l := by
  let e : Fin m × Fin d ≃ Fin (m * d) := finProdFinEquiv
  change (Algebra.leftMulMatrix b (g.val (e.symm (e (i, k))).1 (e.symm (e (j, l))).1))
      (e.symm (e (i, k))).2 (e.symm (e (j, l))).2 = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- **Restriction of scalars of a block diagonal element.** The image in `GL_{md}(F)` of the
block diagonal element of `GL_m(E)` with blocks `γ_a` is the block diagonal element of the shape
`scaledBlockShape B d` with blocks `restrictionEmbedding b m_a γ_a`. -/
theorem restrictionEmbedding_leviEmbedding_scaled (b : Module.Basis (Fin d) F E) {m : ℕ}
    (B : BlockShape m) (hd : 0 < d) (γ : B.Levi E) :
    restrictionEmbedding b m (B.leviEmbedding E γ) =
      (scaledBlockShape B d hd).leviEmbedding F (leviRestriction b B hd γ) := by
  apply Units.ext
  apply Matrix.ext
  intro p q
  obtain ⟨⟨s, k⟩, rfl⟩ := (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).surjective p
  obtain ⟨⟨t, l⟩, rfl⟩ := (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).surjective q
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective s
  obtain ⟨⟨j, c⟩, rfl⟩ := B.indexEquiv.surjective t
  change (restrictionEmbedding b m (B.leviEmbedding E γ)).val
      (finProdFinEquiv (B.index i a, k)) (finProdFinEquiv (B.index j c, l)) =
    ((scaledBlockShape B d hd).leviEmbedding F (leviRestriction b B hd γ)).val
      (finProdFinEquiv (B.index i a, k)) (finProdFinEquiv (B.index j c, l))
  rw [restrictionEmbedding_apply_finProd, ← scaledBlockShape_index B hd i a k,
    ← scaledBlockShape_index B hd j c l]
  by_cases hij : i = j
  · subst hij
    rw [BlockShape.leviEmbedding_apply_same, BlockShape.leviEmbedding_apply_same,
      leviRestriction_apply, restrictionEmbedding_apply_finProd]
  · rw [BlockShape.leviEmbedding_apply_ne (B := B) (R := E) (hij := hij),
      BlockShape.leviEmbedding_apply_ne (B := scaledBlockShape B d hd) (R := F) (hij := hij)]
    simp

/-- Restriction of scalars respects equality of characteristic polynomials. -/
theorem charpoly_restrictionMatrixAlgHom_congr {σ : E ≃ₐ[F] E} (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) {m : ℕ} {A A' : Matrix (Fin m) (Fin m) E}
    (hA : A.charpoly = A'.charpoly) :
    (restrictionMatrixAlgHom b m A).charpoly = (restrictionMatrixAlgHom b m A').charpoly := by
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  rw [charpoly_restrictionMatrixAlgHom h, charpoly_restrictionMatrixAlgHom h]
  refine Finset.prod_congr rfl fun i _ => ?_
  have key (C : Matrix (Fin m) (Fin m) E) :
      (C.map ((σ ^ (i : ℕ) : E ≃ₐ[F] E))).charpoly =
        C.charpoly.map ((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E) :=
    Matrix.charpoly_map C ((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E)
  rw [key, key, hA]

end Restriction

section Parabolic

variable {R : Type u} [CommRing R] {n : ℕ} (B : BlockShape n)

/-- Multiplying a block diagonal element by an element of the block unipotent radical does not
change its characteristic polynomial. -/
theorem charpoly_leviEmbedding_mul_unipotent (x : B.Levi R) {u : GeneralLinear n R}
    (hu : u ∈ B.unipotentSubgroup R) :
    (B.leviEmbedding R x * u).val.charpoly = (B.leviEmbedding R x).val.charpoly := by
  obtain ⟨p, hp, rfl⟩ := hu
  have hp1 : B.leviProjection R p = 1 := hp
  have h := TwistedLocalDescent.charpoly_parabolic B (B.leviInParabolic R x * p)
  rw [map_mul, BlockShape.leviProjection_section, hp1, mul_one] at h
  rw [charpoly_leviEmbedding]
  exact h

end Parabolic

end Langlands.BaseChange
