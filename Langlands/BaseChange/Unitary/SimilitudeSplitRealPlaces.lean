import Langlands.BaseChange.SplitPlaceCompletionCoordinates
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Infinite places in split tensor coordinates

The coordinates of a split completed tensor enumerate the actual completions above
the base place. At a real base place every factor in this enumeration is real.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open NumberField Global.AdelicFunctoriality
open scoped NumberField.LiesOver InfiniteExtension TensorProduct

universe u v

variable {k : Type u} {L : Type v} [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] {l : ℕ}

/-- In the split tensor at an infinite place, each coordinate of the split
isomorphism is the corresponding completed evaluation after scalar inclusion. -/
theorem exists_infinitePlaceEnumeration_of_splitTensor (v : InfinitePlace k)
    (e : v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion)) :
    ∃ ι : Fin l ≃ InfinitePlacesAbove L v, ∀ y i,
      infiniteTensorMap v y (ι i) =
        algebraMap v.Completion (ι i).1.Completion (e y i) := by
  classical
  let g := e.symm.trans (infiniteTensorEquiv v)
  have heval (w : InfinitePlacesAbove L v) : ∃ i, ∀ x, g x w =
      algebraMap v.Completion w.1.Completion (x i) :=
    exists_eval_of_algHom_pi
      ((Pi.evalAlgHom v.Completion (fun w : InfinitePlacesAbove L v => w.1.Completion) w).comp
        g.toAlgHom)
  choose idx hidx using heval
  have hinj : Function.Injective idx := by
    intro w w' hww'
    by_contra hne
    let t : ∀ z : InfinitePlacesAbove L v, z.1.Completion := Pi.single w 1
    have h1 := hidx w (g.symm t)
    have h2 := hidx w' (g.symm t)
    rw [AlgEquiv.apply_symm_apply] at h1 h2
    have ht1 : t w = 1 := Pi.single_eq_same w 1
    have ht2 : t w' = 0 := Pi.single_eq_of_ne' hne 1
    rw [ht1, ← map_one (algebraMap v.Completion w.1.Completion)] at h1
    rw [ht2, ← map_zero (algebraMap v.Completion w'.1.Completion), ← hww'] at h2
    exact one_ne_zero ((algebraMap v.Completion w.1.Completion).injective h1 |>.trans
      ((algebraMap v.Completion w'.1.Completion).injective h2).symm)
  have hsurj : Function.Surjective idx := by
    intro i
    by_contra hi
    push Not at hi
    let x : Fin l → v.Completion := Pi.single i 1
    have hx : g x = 0 := by
      funext w
      rw [hidx w]
      simp [x, Pi.single_eq_of_ne (hi w)]
    have h := congrFun (g.injective (hx.trans (map_zero g).symm)) i
    simp [x] at h
  let j := Equiv.ofBijective idx ⟨hinj, hsurj⟩
  refine ⟨j.symm, fun y i => ?_⟩
  have h := hidx (j.symm i) (e y)
  change infiniteTensorEquiv v (e.symm (e y)) (j.symm i) =
    algebraMap v.Completion (j.symm i).1.Completion (e y (j (j.symm i))) at h
  simpa only [e.symm_apply_apply, j.apply_symm_apply, infiniteTensorEquiv_apply] using h

/-- The place enumeration determined by the coordinates of a split tensor. -/
def splitInfinitePlaceAboveEquiv (v : InfinitePlace k)
    (e : v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion)) :
    Fin l ≃ InfinitePlacesAbove L v :=
  (exists_infinitePlaceEnumeration_of_splitTensor v e).choose

theorem infiniteTensorMap_splitInfinitePlaceAboveEquiv (v : InfinitePlace k)
    (e : v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion))
    (y : v.Completion ⊗[k] L) (i : Fin l) :
    infiniteTensorMap v y (splitInfinitePlaceAboveEquiv v e i) =
      algebraMap v.Completion (splitInfinitePlaceAboveEquiv v e i).1.Completion (e y i) :=
  (exists_infinitePlaceEnumeration_of_splitTensor v e).choose_spec y i

/-- A completed inclusion at a place above a split infinite place is onto. -/
theorem surjective_algebraMap_of_splitInfinitePlace (v : InfinitePlace k)
    (e : v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion))
    (w : InfinitePlacesAbove L v) :
    Function.Surjective (algebraMap v.Completion w.1.Completion) := by
  classical
  obtain ⟨i, rfl⟩ := (splitInfinitePlaceAboveEquiv v e).surjective w
  intro z
  let t : ∀ w' : InfinitePlacesAbove L v, w'.1.Completion :=
    Pi.single (splitInfinitePlaceAboveEquiv v e i) z
  let y := (infiniteTensorEquiv v).symm t
  refine ⟨e y i, (infiniteTensorMap_splitInfinitePlaceAboveEquiv v e y i).symm.trans ?_⟩
  change infiniteTensorEquiv v ((infiniteTensorEquiv v).symm t) (splitInfinitePlaceAboveEquiv v e i)
    = z
  rw [AlgEquiv.apply_symm_apply]
  exact Pi.single_eq_same _ _

/-- Above a split real place all infinite places are real. -/
theorem isReal_of_splitInfinitePlace (v : InfinitePlace k) (hv : v.IsReal)
    (e : v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion))
    (w : InfinitePlacesAbove L v) : w.1.IsReal := by
  have hd : Module.finrank v.Completion w.1.Completion = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap v.Completion w.1.Completion).injective,
        surjective_algebraMap_of_splitInfinitePlace v e w⟩
  have hm := InfinitePlace.mult_mul_finrank v w.1
  rw [hv.mult_eq_one, hd, mul_one] at hm
  rcases w.1.isReal_or_isComplex with hr | hc
  · exact hr
  · rw [hc.mult_eq_two] at hm
    omega

private def infinitePlacesAboveEquivFiber (v : InfinitePlace k) :
    InfinitePlacesAbove L v ≃ {w : InfinitePlace L // w.comap (algebraMap k L) = v} :=
  Equiv.subtypeEquivRight fun w =>
    ⟨fun h => letI := h; InfinitePlace.LiesOver.comap_eq w v,
      fun h => by subst v; exact ⟨rfl⟩⟩

/-- Enumerate the infinite places of the extension in the order determined by
the split tensors of the base places. -/
def splitInfinitePlaceEquiv
    (e : ∀ v : InfinitePlace k,
      v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion)) :
    InfinitePlace k × Fin l ≃ InfinitePlace L :=
  (Equiv.sigmaEquivProd (InfinitePlace k) (Fin l)).symm.trans
    ((Equiv.sigmaCongrRight fun v =>
      (splitInfinitePlaceAboveEquiv v (e v)).trans (infinitePlacesAboveEquivFiber v)).trans
      (Equiv.sigmaFiberEquiv fun w : InfinitePlace L => w.comap (algebraMap k L)))

@[simp] theorem splitInfinitePlaceEquiv_apply
    (e : ∀ v : InfinitePlace k,
      v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion))
    (v : InfinitePlace k) (i : Fin l) :
    splitInfinitePlaceEquiv e (v, i) = (splitInfinitePlaceAboveEquiv v (e v) i).1 :=
  rfl

/-- An extension split at every infinite place of a totally real field is
itself totally real. -/
theorem isTotallyReal_of_splitInfinitePlaces [IsTotallyReal k]
    (e : ∀ v : InfinitePlace k,
      v.Completion ⊗[k] L ≃ₐ[v.Completion] (Fin l → v.Completion)) : IsTotallyReal L where
  isReal w :=
    let v := w.comap (algebraMap k L)
    isReal_of_splitInfinitePlace v (IsTotallyReal.isReal v) (e v) ⟨w, ⟨rfl⟩⟩
