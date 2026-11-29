import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.BaseChange.SplitPlace

/-!
# Actual completion coordinates at a split place

`SplitPlaceCompletionCoordinatesStatement`: at a finite place `p` where `L/K` is cyclic-shift
split for `σ`, the places of `L` above `p` can be enumerated by `Fin l` so that the
coordinates of a split isomorphism `K_p ⊗_K L ≃ K_p^l` are the actual completions above `p`
(the components of `finiteTensorMap p`), and `id ⊗ σ` acts as the forward cyclic shift.
`splitPlaceCompletionCoordinates` proves it. See the paired Markdown.
-/

noncomputable section

universe u v

set_option autoImplicit false

namespace Langlands.BaseChange

open Global Global.AdelicFunctoriality IsDedekindDomain
open scoped NumberField FiniteExtension TensorProduct BigOperators

/-- An algebra homomorphism from `A^l` to a field over `A` is a coordinate evaluation. -/
theorem exists_eval_of_algHom_pi {A B : Type*} [Field A] [Field B] [Algebra A B] {l : ℕ}
    (f : (Fin l → A) →ₐ[A] B) : ∃ i, ∀ x, f x = algebraMap A B (x i) := by
  classical
  let δ (i : Fin l) : Fin l → A := Pi.single i 1
  have hsum : (∑ i, δ i) = 1 := by
    funext i
    simp [δ, Finset.sum_apply, Pi.single_apply]
  obtain ⟨i, hi⟩ : ∃ i, f (δ i) ≠ 0 := by
    by_contra! h
    have he := congrArg f hsum
    exact zero_ne_one (by simpa only [map_sum, h, Finset.sum_const_zero, map_one] using he)
  have hid : δ i * δ i = δ i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [δ]
    · simp [δ, Pi.single_eq_of_ne h]
  have hfi : f (δ i) = 1 := mul_left_cancel₀ hi (by rw [← map_mul, hid, mul_one])
  refine ⟨i, fun x => ?_⟩
  have hx : δ i * x = δ i * algebraMap A (Fin l → A) (x i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [δ, Pi.algebraMap_apply]
    · simp [δ, Pi.single_eq_of_ne h]
  have h := congrArg f hx
  simpa only [map_mul, hfi, one_mul, AlgHom.commutes] using h

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K)

/-- **Completion coordinates of a split tensor.** For any isomorphism of
`K_p`-algebras `e : K_p ⊗_K L ≃ A^l` with `A = K_p`, there is an enumeration `ι` of the places
of `L` above `p` such that the `i`-th coordinate of `e` is the `ι i`-component of the Library's
`finiteTensorMap p`, read through the completed inclusion `K_p → L_{ι i}`. -/
theorem exists_placeEnumeration_of_splitTensor {l : ℕ}
    (e : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K)) :
    ∃ ι : Fin l ≃ FinitePlacesAbove L p, ∀ y i,
      finiteTensorMap p y (ι i) =
        algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (e y i) := by
  classical
  let T := AlgEquiv.ofBijective (finiteTensorMap (L := L) p) ((completedTensorComparison K L).1 p)
  let g := e.symm.trans T
  have hφ : ∀ w : FinitePlacesAbove L p, ∃ i, ∀ x, g x w =
      algebraMap (p.adicCompletion K) (w.1.adicCompletion L) (x i) := fun w =>
    exists_eval_of_algHom_pi
      ((Pi.evalAlgHom (p.adicCompletion K) (fun w : FinitePlacesAbove L p => w.1.adicCompletion L)
        w).comp g.toAlgHom)
  choose idx hidx using hφ
  have hinj : Function.Injective idx := by
    intro w w' hww'
    by_contra hne
    let t : ∀ z : FinitePlacesAbove L p, z.1.adicCompletion L := Pi.single w 1
    have h1 := hidx w (g.symm t)
    have h2 := hidx w' (g.symm t)
    rw [AlgEquiv.apply_symm_apply] at h1 h2
    have ht1 : t w = 1 := Pi.single_eq_same w 1
    have ht2 : t w' = 0 := Pi.single_eq_of_ne' hne 1
    rw [ht1, ← map_one (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))] at h1
    rw [ht2, ← map_zero (algebraMap (p.adicCompletion K) (w'.1.adicCompletion L)), ← hww'] at h2
    have e1 := (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)).injective h1
    have e2 := (algebraMap (p.adicCompletion K) (w'.1.adicCompletion L)).injective h2
    exact one_ne_zero (e1.trans e2.symm)
  have hsurj : Function.Surjective idx := by
    intro j
    by_contra hj
    push Not at hj
    let x : Fin l → p.adicCompletion K := Pi.single j 1
    have hgx : g x = 0 := by
      funext w
      rw [hidx w]
      simp [x, Pi.single_eq_of_ne (hj w)]
    have hx0 : x = 0 := g.injective (hgx.trans (map_zero g).symm)
    have := congrFun hx0 j
    simp [x] at this
  let ι := (Equiv.ofBijective idx ⟨hinj, hsurj⟩).symm
  refine ⟨ι, fun y i => ?_⟩
  have h := hidx (ι i) (e y)
  have hι : idx (ι i) = i := (Equiv.ofBijective idx ⟨hinj, hsurj⟩).apply_symm_apply i
  rw [hι] at h
  refine Eq.trans ?_ h
  change finiteTensorMap p y (ι i) = T (e.symm (e y)) (ι i)
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- In the coordinates of `exists_placeEnumeration_of_splitTensor`, the matrix map of the
`ι i`-component of `finiteTensorMap p` is the `i`-th coordinate followed by the completed
inclusion. -/
theorem generalLinear_tensorComponent_eq {l n : ℕ}
    (e : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (e y i))
    (i : Fin l) (g : GeneralLinear n (p.adicCompletion K ⊗[K] L)) :
    Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) (ι i)).comp
          (finiteTensorMap p).toRingHom) g =
      Matrix.GeneralLinearGroup.map
        (algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L))
        (Matrix.GeneralLinearGroup.map
          ((Pi.evalRingHom (fun _ : Fin l => p.adicCompletion K) i).comp e.toRingHom) g) :=
  Matrix.GeneralLinearGroup.ext fun a b => hι (g a b) i

/-- **Actual completion coordinates at a split place.** Let `p` be a finite place of `K` at
which `L` is cyclic-shift split for `σ`: some `K_p`-algebra isomorphism
`K_p ⊗_K L ≃ K_p^l` carries `id ⊗ σ` to the cyclic shift. Then there are an enumeration `ι` of
the places of `L` above `p` by `Fin l` and an isomorphism of `K_p`-algebras
`Θ : K_p ⊗_K L ≃ K_p^l` such that the `i`-th coordinate of `Θ` is the `ι i`-component of
`finiteTensorMap p` read through the completed inclusion `K_p → L_{ι i}`, and `Θ` carries
`id ⊗ σ` to `splitCyclicShift K_p l`, i.e. `Θ ((id ⊗ σ) y) i = Θ y (i + 1)`. -/
def SplitPlaceCompletionCoordinatesStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : Langlands.Global.FinitePlace K) (σ : L ≃ₐ[K] L) (l : ℕ),
    TraceFormula.IsCyclicShiftSplit K L (p.adicCompletion K) σ l →
    ∃ (ι : Fin l ≃ FinitePlacesAbove L p)
      (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K)),
      (∀ y i, finiteTensorMap p y (ι i) =
        algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i)) ∧
      ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
          p.adicCompletion K) σ y) = splitCyclicShift (p.adicCompletion K) l (Θ y)

/-- Proof of `SplitPlaceCompletionCoordinatesStatement`: take the isomorphism of the split
hypothesis and the enumeration of `exists_placeEnumeration_of_splitTensor`. -/
theorem splitPlaceCompletionCoordinates : SplitPlaceCompletionCoordinatesStatement.{u, v} := by
  intro K L _ _ _ _ _ p σ l hsplit
  obtain ⟨e, he⟩ := hsplit
  obtain ⟨ι, hι⟩ := exists_placeEnumeration_of_splitTensor p e
  refine ⟨ι, e, hι, fun y => ?_⟩
  funext i
  rw [he y, splitCyclicShift_apply]

end Langlands.BaseChange
