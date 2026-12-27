import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Transposes of coweight isomorphisms carrying roots to roots

Let `P_H` and `P_S` be root data on lattice pairs `(X_H, Y_H)` and `(X_S, Y_S)`, and let
`ℓ : Y_H ≃ Y_S` be an isomorphism of coweight lattices. Suppose `ℓ` carries roots to roots in
the sense that for every index `i` of `P_H` there is an index `j` of `P_S` with
`ℓ (α_i^∨) = β_j^∨` and `⟨α_i, y⟩ = ⟨β_j, ℓ y⟩` for all `y`. The transpose
`ℓ^∨ : X_S ≃ X_H` of `ℓ`, defined by `⟨ℓ^∨ χ, y⟩ = ⟨χ, ℓ y⟩`, then intertwines the reflection
`s_{α_i}` with `s_{β_j}`, so that every element of the Weyl group of `P_H` is intertwined with some
element of the Weyl group of `P_S`. Consequently, pulling back along `ℓ^∨` a bilinear form on
`Hom(X_S, K)` invariant under the Weyl group of `P_S` gives a bilinear form on `Hom(X_H, K)`
invariant under the Weyl group of `P_H`. -/

noncomputable section

namespace Langlands.LinearAlgebra.RootDatumTranspose

variable {ιH ιS XH YH XS YS : Type*} [AddCommGroup XH] [AddCommGroup YH] [AddCommGroup XS]
  [AddCommGroup YS]

section Transpose

variable (PH : RootDatum ιH XH YH) (PS : RootDatum ιS XS YS) (ell : YH ≃+ YS)

/-- The transpose `ℓ^∨ : X_S ≃ X_H` of a coweight isomorphism `ℓ : Y_H ≃ Y_S`, for the perfect
root-datum pairings. -/
def transpose : XS ≃ₗ[ℤ] XH :=
  PS.toLinearMap.toPerfPair.trans
    ((ell.toIntLinearEquiv.dualMap).trans PH.toLinearMap.toPerfPair.symm)

/-- The defining property of the transpose. -/
theorem pairing_transpose (χ : XS) (y : YH) :
    PH.toLinearMap (transpose PH PS ell χ) y = PS.toLinearMap χ (ell y) := by
  change PH.toLinearMap (PH.toLinearMap.toPerfPair.symm
    (ell.toIntLinearEquiv.dualMap (PS.toLinearMap.toPerfPair χ))) y = _
  rw [LinearMap.apply_symm_toPerfPair_self]
  rfl

/-- The transpose is determined by its defining property. -/
theorem transpose_eq {χ : XS} {x : XH} (h : ∀ y, PH.toLinearMap x y = PS.toLinearMap χ (ell y)) :
    transpose PH PS ell χ = x := by
  apply PH.toLinearMap.toPerfPair.injective
  apply LinearMap.ext
  intro y
  rw [LinearMap.toPerfPair_apply, LinearMap.toPerfPair_apply, pairing_transpose, h]

variable {PH PS ell}

/-- If `ℓ` carries the coroot `α_i^∨` to `β_j^∨` and `α_i` is the pullback of `β_j`, the
transpose carries `β_j` to `α_i`. -/
theorem transpose_root {i : ιH} {j : ιS}
    (hroot : ∀ y, PH.toLinearMap (PH.root i) y = PS.toLinearMap (PS.root j) (ell y)) :
    transpose PH PS ell (PS.root j) = PH.root i :=
  transpose_eq PH PS ell fun y => hroot y

/-- The transpose intertwines the reflections `s_{β_j}` and `s_{α_i}`. -/
theorem reflection_transpose {i : ιH} {j : ιS} (hcoroot : ell (PH.coroot i) = PS.coroot j)
    (hroot : ∀ y, PH.toLinearMap (PH.root i) y = PS.toLinearMap (PS.root j) (ell y)) (χ : XS) :
    PH.reflection i (transpose PH PS ell χ) = transpose PH PS ell (PS.reflection j χ) := by
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_zsmul,
    transpose_root hroot]
  congr 2
  change PH.toLinearMap (transpose PH PS ell χ) (PH.coroot i) =
    PS.toLinearMap χ (PS.coroot j)
  rw [pairing_transpose, hcoroot]

/-- **Weyl groups.** If `ℓ` carries roots to roots, every element of the Weyl group of `P_H` is
intertwined by the transpose with an element of the Weyl group of `P_S`. -/
theorem exists_weyl_transpose
    (h : ∀ i, ∃ j, ell (PH.coroot i) = PS.coroot j ∧
      ∀ y, PH.toLinearMap (PH.root i) y = PS.toLinearMap (PS.root j) (ell y))
    (w : PH.weylGroup) :
    ∃ w' : PS.weylGroup, ∀ χ : XS,
      w.val.weightEquiv (transpose PH PS ell χ) = transpose PH PS ell (w'.val.weightEquiv χ) := by
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    obtain ⟨j, hcoroot, hroot⟩ := h i
    refine ⟨RootPairing.weylGroup.ofIdx PS j, fun χ => ?_⟩
    change (RootPairing.Equiv.reflection PH i).weightEquiv _ =
      transpose PH PS ell ((RootPairing.Equiv.reflection PS j).weightEquiv χ)
    rw [RootPairing.Equiv.reflection_weightEquiv, RootPairing.Equiv.reflection_weightEquiv]
    exact reflection_transpose hcoroot hroot χ
  | one => exact ⟨1, fun χ => rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨x', hx'⟩ := ihx
    obtain ⟨y', hy'⟩ := ihy
    refine ⟨x' * y', fun χ => ?_⟩
    change x.weightEquiv (y.weightEquiv (transpose PH PS ell χ)) =
      transpose PH PS ell (x'.val.weightEquiv (y'.val.weightEquiv χ))
    rw [hy', hx']

end Transpose

section Forms

variable {K : Type*} [Field K]

/-- Precomposition with an additive isomorphism, as a linear equivalence of `K`-valued
homomorphism spaces. -/
def precomp {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    (B →+ K) ≃ₗ[K] (A →+ K) where
  toFun U := U.comp e.toAddMonoidHom
  invFun V := V.comp e.symm.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv U := AddMonoidHom.ext fun b => congrArg U (e.apply_symm_apply b)
  right_inv V := AddMonoidHom.ext fun a => congrArg V (e.symm_apply_apply a)

@[simp] theorem precomp_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (U : B →+ K) (a : A) : precomp e U a = U (e a) := rfl

/-- Pulling back a bilinear form along a linear equivalence preserves nondegeneracy. -/
theorem nondegenerate_compl₁₂ {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] {q : LinearMap.BilinForm K N} (hq : q.Nondegenerate) (φ : M ≃ₗ[K] N) :
    (q.compl₁₂ φ.toLinearMap φ.toLinearMap).Nondegenerate := by
  refine ⟨fun U hU => ?_, fun V hV => ?_⟩
  · apply φ.injective
    rw [map_zero]
    refine hq.1 _ fun W => ?_
    have h := hU (φ.symm W)
    simpa using h
  · apply φ.injective
    rw [map_zero]
    refine hq.2 _ fun W => ?_
    have h := hV (φ.symm W)
    simpa using h

variable {PH : RootDatum ιH XH YH} {PS : RootDatum ιS XS YS} {ell : YH ≃+ YS}

/-- The pullback along the transpose `ℓ^∨` of a bilinear form on `Hom(X_S, K)`. -/
def transferForm (PH : RootDatum ιH XH YH) (PS : RootDatum ιS XS YS) (ell : YH ≃+ YS)
    (q : LinearMap.BilinForm K (XS →+ K)) : LinearMap.BilinForm K (XH →+ K) :=
  q.compl₁₂ (precomp (transpose PH PS ell).toAddEquiv).toLinearMap
    (precomp (transpose PH PS ell).toAddEquiv).toLinearMap

theorem transferForm_apply (q : LinearMap.BilinForm K (XS →+ K)) (U V : XH →+ K) :
    transferForm PH PS ell q U V =
      q (U.comp (transpose PH PS ell).toAddEquiv.toAddMonoidHom)
        (V.comp (transpose PH PS ell).toAddEquiv.toAddMonoidHom) := rfl

theorem transferForm_isSymm {q : LinearMap.BilinForm K (XS →+ K)} (hq : q.IsSymm) :
    (transferForm PH PS ell q).IsSymm :=
  ⟨fun _ _ => hq.eq _ _⟩

theorem transferForm_nondegenerate {q : LinearMap.BilinForm K (XS →+ K)} (hq : q.Nondegenerate) :
    (transferForm PH PS ell q).Nondegenerate :=
  nondegenerate_compl₁₂ hq _

/-- **Weyl invariance of the transferred form.** If `ℓ` carries roots to roots and `q` is
invariant under the Weyl group of `P_S`, the transferred form is invariant under the Weyl group
of `P_H`. -/
theorem transferForm_weyl
    (h : ∀ i, ∃ j, ell (PH.coroot i) = PS.coroot j ∧
      ∀ y, PH.toLinearMap (PH.root i) y = PS.toLinearMap (PS.root j) (ell y))
    {q : LinearMap.BilinForm K (XS →+ K)}
    (hq : ∀ w : PS.weylGroup, ∀ U V : XS →+ K,
      q (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = q U V)
    (w : PH.weylGroup) (U V : XH →+ K) :
    transferForm PH PS ell q (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) =
      transferForm PH PS ell q U V := by
  obtain ⟨w', hw'⟩ := exists_weyl_transpose h w
  rw [transferForm_apply, transferForm_apply,
    ← hq w' (U.comp (transpose PH PS ell).toAddEquiv.toAddMonoidHom)
      (V.comp (transpose PH PS ell).toAddEquiv.toAddMonoidHom)]
  have hU : (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom).comp
        (transpose PH PS ell).toAddEquiv.toAddMonoidHom =
      (U.comp (transpose PH PS ell).toAddEquiv.toAddMonoidHom).comp
        w'.val.weightEquiv.toLinearMap.toAddMonoidHom :=
    AddMonoidHom.ext fun χ => congrArg U (hw' χ)
  have hV : (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom).comp
        (transpose PH PS ell).toAddEquiv.toAddMonoidHom =
      (V.comp (transpose PH PS ell).toAddEquiv.toAddMonoidHom).comp
        w'.val.weightEquiv.toLinearMap.toAddMonoidHom :=
    AddMonoidHom.ext fun χ => congrArg V (hw' χ)
  rw [hU, hV]

end Forms

end Langlands.LinearAlgebra.RootDatumTranspose
