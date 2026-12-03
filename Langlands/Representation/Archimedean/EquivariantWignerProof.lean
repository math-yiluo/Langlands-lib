import Langlands.Representation.Archimedean.EquivariantWignerStatement

/-! # The group-equivariant Wigner homotopy -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Wigner contraction on the group-equivariant relative complex. -/
theorem equivariantWigner : EquivariantWignerStatement := by
  intro K L _ _ _ P V W _ _ _ _ ρ τ π σ hρ hτ ι _ a b hsym hinv hgroup hD q
  let ν := ρ.tprod τ
  let tensorLie := lieTensorRepresentation π σ
  let T := wignerOperator π σ
  let D := casimirDifference a b π σ
  have htensorLie (k : K) (X : L) (t : V ⊗[ℂ] W) :
      ν k (tensorLie X t) = tensorLie (P.ad k X) (ν k t) := by
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [ν, tensorLie, lieTensorRepresentation_tmul, Representation.tprod_apply,
        map_add, TensorProduct.map_tmul, hρ, hτ]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hT (k : K) (X : L) (t : V ⊗[ℂ] W) :
      ν k (T X t) = T (P.ad k X) (ν k t) := by
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [ν, T, wignerOperator_tmul, Representation.tprod_apply, map_sub,
        TensorProduct.map_tmul, hρ, hτ]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hDgroup (k : K) (t : V ⊗[ℂ] W) : ν k (D t) = D (ν k t) := by
    have H := sum_bilinear_eq_of_sum_tmul_eq
      (LinearMap.mk₂ ℂ (fun X Y : L => T Y (tensorLie X (ν k t)))
        (fun _ _ _ => by simp)
        (fun _ _ _ => by simp)
        (fun _ _ _ => by simp)
        (fun _ _ _ => by simp)) (hgroup k)
    simp only [LinearMap.mk₂_apply] at H
    change ν k (casimirDifference a b π σ t) = casimirDifference a b π σ (ν k t)
    rw [← sum_wignerOperator_lieTensorRepresentation hsym,
      ← sum_wignerOperator_lieTensorRepresentation hsym, map_sum]
    change (∑ j, ν k (T (b j) (tensorLie (a j) t))) =
      ∑ j, T (b j) (tensorLie (a j) (ν k t))
    simpa only [hT, htensorLie] using H
  have hHgroup {j : ℕ} {f : L [⋀^Fin (j + 1)]→ₗ[ℂ] V ⊗[ℂ] W}
      (hf : f ∈ P.equivariantCochains ν (j + 1)) :
      wignerHomotopy a b π σ j f ∈ P.equivariantCochains ν j := by
    intro k x
    rw [wignerHomotopy_apply, wignerHomotopy_apply, map_sum]
    let y : Fin j → L := fun i => P.ad k (x i)
    have H := sum_bilinear_eq_of_sum_tmul_eq
      (LinearMap.mk₂ ℂ (fun X Y : L => T Y (consLinearMap f y X))
        (fun _ _ _ => by simp)
        (fun _ _ _ => by simp)
        (fun _ _ _ => by simp)
        (fun _ _ _ => by simp)) (hgroup k)
    simp only [LinearMap.mk₂_apply, consLinearMap_apply] at H
    trans ∑ r, T (P.ad k (b r)) (f (Fin.cons (P.ad k (a r)) y))
    · exact H.symm
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hy : Fin.cons (P.ad k (a r)) y =
          fun i => P.ad k ((Fin.cons (a r) x : Fin (j + 1) → L) i) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [y]
      rw [hy, hf k, hT]
  let E : Module.End ℂ (V ⊗[ℂ] W) := (LinearEquiv.ofBijective D hD).symm.toLinearMap
  have hED (t : V ⊗[ℂ] W) : E (D t) = t := LinearEquiv.ofBijective_symm_apply_apply _ t
  have hDE (t : V ⊗[ℂ] W) : D (E t) = t := LinearEquiv.apply_ofBijective_symm_apply _ t
  have hE (X : L) : E * tensorLie X = tensorLie X * E := by
    refine LinearMap.ext fun t => hD.1 ?_
    have H := LinearMap.congr_fun (casimirDifference_commute hinv π σ X) (E t)
    change D (tensorLie X (E t)) = tensorLie X (D (E t)) at H
    change D (E (tensorLie X t)) = D (tensorLie X (E t))
    rw [hDE, H, hDE]
  have hEgroup (k : K) (t : V ⊗[ℂ] W) : E (ν k t) = ν k (E t) := by
    apply hD.1
    rw [hDE, ← hDgroup, hDE]
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr ?_)
  rintro ⟨z, hz⟩ -
  have hzC := Submodule.mem_inf.mp (Submodule.mem_inf.mp hz).1
  have hzD : chevalleyEilenbergDifferential tensorLie q z = 0 :=
    LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).2
  cases q with
  | zero =>
    have hz0 : z = 0 := by
      ext x
      have H := wignerHomotopy_identity_zero hsym π σ z x
      change ∑ l, T (b l) (chevalleyEilenbergDifferential tensorLie 0 z (Fin.cons (a l) x)) = D (z x) at H
      simp only [hzD, Pi.zero_apply, map_zero, Finset.sum_const_zero] at H
      rw [zero_apply, ← hED (z x), ← H, map_zero]
    subst hz0
    exact Submodule.zero_mem _
  | succ q =>
    let f := wignerHomotopy a b π σ q z
    refine ⟨E.compAlternatingMap f, ⟨?_, ?_⟩, ?_⟩
    · exact compAlternatingMap_mem_relativeCochains tensorLie P.kAlgebra E (fun X _ => hE X)
        (wignerHomotopy_mem_relativeCochains hinv π σ P.kAlgebra hzC.1)
    · intro k x
      change E (f (fun i => P.ad k (x i))) = ν k (E (f x))
      rw [hHgroup hzC.2 k, hEgroup]
    · funext x
      rw [chevalleyEilenbergDifferential_compAlternatingMap _ E hE]
      have hid := wignerHomotopy_identity hsym hinv π σ q z x
      change chevalleyEilenbergDifferential tensorLie q f x +
        ∑ l, T (b l) (chevalleyEilenbergDifferential tensorLie (q + 1) z (Fin.cons (a l) x)) =
          D (z x) at hid
      simp only [hzD, Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at hid
      rw [hid, hED]

end Langlands.Archimedean
