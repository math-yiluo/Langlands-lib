import Langlands.Ngo.GoodCharacteristicProof
import Langlands.GroupScheme.Reductive.RootDatumCorootComparison

/-! # Root-datum equivalences from coroot- and Weyl-compatible coweight isomorphisms -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.DualRealization

set_option autoImplicit false

section RootDatumEquiv

variable {J J' M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
  [AddCommGroup N']

/-- Every element of the Weyl group of a root datum with finitely many roots acts on the
coweights with finite order. -/
theorem isOfFinOrder_coweightEquiv [Finite J'] (P' : RootDatum J' M' N') (w : P'.Aut)
    (hw : w ∈ P'.weylGroup) : IsOfFinOrder w.coweightEquiv := by
  have := Langlands.Ngo.finite_weylGroup P'
  have h1 : IsOfFinOrder (⟨w, hw⟩ : P'.weylGroup) := isOfFinOrder_of_finite _
  have h2 : IsOfFinOrder (RootPairing.Equiv.coweightHom P' w) :=
    (RootPairing.Equiv.coweightHom P').isOfFinOrder (P'.weylGroup.subtype.isOfFinOrder h1)
  obtain ⟨n, hn, h⟩ := h2.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  have := congrArg MulOpposite.unop h
  rwa [MulOpposite.unop_pow, MulOpposite.unop_one] at this

/-- The weight-space isomorphism transposed to the inverse of a coweight isomorphism. -/
def transposeWeight (P : RootDatum J M N) (P' : RootDatum J' M' N') (ℓ : N ≃ₗ[ℤ] N') :
    M ≃ₗ[ℤ] M' :=
  P.toPerfPair.trans (ℓ.symm.dualMap.trans P'.toPerfPair.symm)

theorem toLinearMap_transposeWeight (P : RootDatum J M N) (P' : RootDatum J' M' N')
    (ℓ : N ≃ₗ[ℤ] N') (m : M) (n' : N') :
    P'.toLinearMap (transposeWeight P P' ℓ m) n' = P.toLinearMap m (ℓ.symm n') := by
  have h : P'.toPerfPair (transposeWeight P P' ℓ m) = ℓ.symm.dualMap (P.toPerfPair m) := by
    simp [transposeWeight]
  exact LinearMap.congr_fun h n'

/-- Let `ℓ` be an isomorphism of the coweight lattices of two root data with finitely many
roots. If `ℓ` carries the coroots of the first onto the coroots of the second, and conjugates
each coreflection of the first into the Weyl group of the second, then `ℓ` is the inverse of the
contravariant coweight map of an equivalence of the two root data. -/
theorem exists_rootPairingEquiv_of_coroot_weyl [Finite J'] (P : RootDatum J M N)
    (P' : RootDatum J' M' N') (ℓ : N ≃ₗ[ℤ] N')
    (hcor : ∀ ν, ν ∈ Set.range P.coroot ↔ ℓ ν ∈ Set.range P'.coroot)
    (hweyl : ∀ i, ∃ w ∈ P'.weylGroup,
      ∀ ν, w.coweightEquiv (ℓ ν) = ℓ (P.coreflection i ν)) :
    ∃ f : RootPairing.Equiv P P', ∀ ν', f.coweightEquiv ν' = ℓ.symm ν' := by
  classical
  have hex : ∀ i, ∃ i', P'.coroot i' = ℓ (P.coroot i) := fun i => by
    obtain ⟨i', hi'⟩ := (hcor _).1 ⟨i, rfl⟩
    exact ⟨i', hi'⟩
  choose e he using hex
  have he_bij : Function.Bijective e := by
    constructor
    · intro i j hij
      apply P.coroot.injective
      apply ℓ.injective
      rw [← he, ← he, hij]
    · intro i'
      obtain ⟨i, hi⟩ := (hcor (ℓ.symm (P'.coroot i'))).2 (by simp)
      refine ⟨i, P'.coroot.injective ?_⟩
      rw [he, hi, LinearEquiv.apply_symm_apply]
  let E : J ≃ J' := Equiv.ofBijective e he_bij
  let φ := transposeWeight P P' ℓ
  have hroot : ∀ i, φ (P.root i) = P'.root (e i) := by
    intro i
    obtain ⟨w, hw, hwν⟩ := hweyl i
    let f : N' →ₗ[ℤ] ℤ := P'.toLinearMap (φ (P.root i))
    let g : N' →ₗ[ℤ] ℤ := P'.toLinearMap (P'.root (e i))
    have hmul : w.coweightEquiv * P'.coreflection (e i) =
        (RootPairing.Equiv.reflection P' (e i) * w).coweightEquiv := by
      ext y
      simp
    have hfg : f = g := by
      refine Langlands.LinearAlgebra.eq_functional_of_finiteOrder_reflections
        (P'.coroot (e i)) f g w.coweightEquiv (P'.coreflection (e i)) ?_ ?_ ?_ ?_ ?_
      · change P'.toLinearMap (φ (P.root i)) (P'.coroot (e i)) = 2
        rw [toLinearMap_transposeWeight, he, LinearEquiv.symm_apply_apply]
        exact P.root_coroot_two i
      · exact P'.root_coroot_two (e i)
      · intro y
        obtain ⟨ν, rfl⟩ := ℓ.surjective y
        rw [hwν, P.coreflection_apply, map_sub, map_smul, ← he]
        change _ = ℓ ν - P'.toLinearMap (φ (P.root i)) (ℓ ν) • _
        rw [toLinearMap_transposeWeight, LinearEquiv.symm_apply_apply]
      · intro y
        rw [P'.coreflection_apply]
      · rw [hmul]
        exact isOfFinOrder_coweightEquiv P' _
          (P'.weylGroup.mul_mem (RootPairing.reflection_mem_weylGroup P' (e i)) hw)
    apply P'.toPerfPair.injective
    ext n'
    exact LinearMap.congr_fun hfg n'
  refine ⟨{ weightMap := φ.toLinearMap
            coweightMap := ℓ.symm.toLinearMap
            indexEquiv := E
            weight_coweight_transpose := ?_
            root_weightMap := ?_
            coroot_coweightMap := ?_
            bijective_weightMap := φ.bijective
            bijective_coweightMap := ℓ.symm.bijective }, fun ν' => rfl⟩
  · ext n' m
    change P'.toLinearMap (φ m) n' = P.toLinearMap m (ℓ.symm n')
    exact toLinearMap_transposeWeight P P' ℓ m n'
  · funext i
    exact hroot i
  · funext i'
    change ℓ.symm (P'.coroot i') = P.coroot (E.symm i')
    have h := he (E.symm i')
    change P'.coroot (E (E.symm i')) = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [h, LinearEquiv.symm_apply_apply]

end RootDatumEquiv

end Langlands.Stabilization.Elliptic.DualRealization
