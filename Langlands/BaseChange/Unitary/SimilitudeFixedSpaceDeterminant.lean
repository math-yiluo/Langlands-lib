import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! # Determinants on the fixed space of an isometry -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

private theorem det_sq_eq_one_of_preserves_pairing
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (e : V →ₗ[K] V) (he : ∀ x y, B (e x) (e y) = B x y) :
    e.det ^ 2 = 1 := by
  let i := B.toDual hB
  have h : e.dualMap.comp (i.conj e) = LinearMap.id := by
    apply LinearMap.ext
    intro L
    apply LinearMap.ext
    intro x
    change B (e (i.symm L)) (e x) = L x
    rw [he]
    exact congrArg (fun L' : Module.Dual K V => L' x) (i.apply_symm_apply L)
  have hdet := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_id] at hdet
  have hi : (i.conj e).det = e.det := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  rw [hi, ← pow_two] at hdet
  exact hdet

/-- An endomorphism preserving a nondegenerate pairing and commuting with a
pairing-preserving equivalence has determinant of square one on its fixed
subspace. The pairing on the ambient space may be degenerate on that subspace. -/
theorem exists_det_restrict_fixed_sq_eq_one
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (T : V ≃ₗ[K] V) (hT : ∀ x y, B (T x) (T y) = B x y)
    (e : V →ₗ[K] V) (he : ∀ x y, B (e x) (e y) = B x y)
    (hte : ∀ x, T (e x) = e (T x)) :
    let C := LinearMap.ker (T.toLinearMap - LinearMap.id)
    ∃ h : C ≤ C.comap e, (LinearMap.det (e.restrict h)) ^ 2 = 1 := by
  let D := T.toLinearMap - LinearMap.id
  let C := LinearMap.ker D
  have hD (x : V) : D x = T x - x := rfl
  have hfix (x : V) : x ∈ C ↔ T x = x := by
    rw [LinearMap.mem_ker, hD, sub_eq_zero]
  have heC : C ≤ C.comap e := by
    intro x hx
    exact (hfix (e x)).2 ((hte x).trans (congrArg e ((hfix x).1 hx)))
  let B' := B.compLeft D
  have hL : C ≤ B'.ker := by
    intro x hx
    rw [LinearMap.mem_ker]
    change B (D x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  have hR : C ≤ B'.flip.ker := by
    intro y hy
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    change B (D x) y = 0
    rw [hD, map_sub, LinearMap.sub_apply, sub_eq_zero]
    simpa only [(hfix y).1 hy] using hT x y
  let BQ := B'.liftQ₂ C C hL hR
  have hBQ : BQ.Nondegenerate := by
    constructor
    · intro x hx
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        apply (Submodule.Quotient.mk_eq_zero C).2
        exact LinearMap.mem_ker.mpr (hB.1 _ (fun y => hx (Submodule.Quotient.mk y)))
    · intro y hy
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        apply (Submodule.Quotient.mk_eq_zero C).2
        apply LinearMap.mem_ker.mpr
        apply hB.2
        intro x
        obtain ⟨z, rfl⟩ := T.surjective x
        have h := hy (Submodule.Quotient.mk z)
        change B (D z) y = 0 at h
        rw [hD, map_sub, LinearMap.sub_apply, sub_eq_zero] at h
        rw [hD, map_sub, hT, sub_eq_zero]
        exact h.symm
  let eQ := C.mapQ C e heC
  have heQ (x y : V ⧸ C) : BQ (eQ x) (eQ y) = BQ x y := by
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        change B (D (e x)) (e y) = B (D x) y
        have heD : D (e x) = e (D x) := by rw [hD, hD, map_sub, hte]
        rw [heD, he]
  have hd := det_sq_eq_one_of_preserves_pairing hB e he
  have hdQ := det_sq_eq_one_of_preserves_pairing hBQ eQ heQ
  have hp : e.det = (e.restrict heC).det * eQ.det := LinearMap.det_eq_det_mul_det C e heC
  refine ⟨heC, ?_⟩
  rwa [hp, mul_pow, hdQ, mul_one] at hd

/-- Transport the fixed-space determinant to an isomorphic intertwining space. -/
theorem det_sq_eq_one_of_equiv_fixed
    {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (T : V ≃ₗ[K] V) (hT : ∀ x y, B (T x) (T y) = B x y)
    (e : Module.End K V) (he : ∀ x y, B (e x) (e y) = B x y)
    (hte : ∀ x, T (e x) = e (T x))
    (u : U ≃ₗ[K] LinearMap.ker (T.toLinearMap - LinearMap.id))
    (a : Module.End K U) (hu : ∀ x, (u (a x)).val = e (u x).val) :
    a.det ^ 2 = 1 := by
  obtain ⟨hW, hd⟩ := exists_det_restrict_fixed_sq_eq_one hB T hT e he hte
  have hconj : u.conj a = e.restrict hW := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (u (a (u.symm x))).val = e x.val
    rw [hu, u.apply_symm_apply]
  have hdet : (u.conj a).det = a.det := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  rw [← hdet, hconj]
  exact hd

end Langlands.BaseChange.Unitary
