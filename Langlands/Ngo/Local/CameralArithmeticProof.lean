import Langlands.Ngo.Local.CameralArithmetic

/-! # Restricting arithmetic actions to the cameral branch -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum

universe u v t

namespace CameralArithmetic

variable {K : Type u} [Field K] (D : BasedDatum.{v,u,u}) (π : Inertia K →* D.datum.weylGroup)
  {Γ : Type t} [Group Γ] (N : Subgroup Γ) [N.Normal] (iN : Inertia K ≃* N)
  (σ : Γ →* RingAut (GeometricClosure K)) (A : Γ →* D.datum.Aut)
  (hσ : ∀ i z, σ (iN i).val z = i z) (hA : ∀ i, A (iN i).val = (π i).val)

include hσ hA in
private theorem conjugate (γ : Γ) (i' : Inertia K) :
    ∃ i, (iN i).val = γ⁻¹ * (iN i').val * γ ∧
      (∀ z, σ γ (i z) = i' (σ γ z)) ∧ (π i).val = (A γ)⁻¹ * (π i').val * A γ := by
  have hmem : γ⁻¹ * (iN i').val * γ ∈ N := by
    simpa only [inv_inv] using
      (inferInstance : N.Normal).conj_mem _ (iN i').property γ⁻¹
  obtain ⟨i, hi⟩ := iN.surjective ⟨_, hmem⟩
  have he : (iN i).val = γ⁻¹ * (iN i').val * γ := congrArg Subtype.val hi
  refine ⟨i, he, ?_, ?_⟩
  · intro z
    have h : γ * (iN i).val = (iN i').val * γ := by
      rw [he, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← hσ i, ← hσ i', ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul,
      ← map_mul, h]
  · rw [← hA, ← hA, he, map_mul, map_mul, map_inv]

include hσ hA in
private theorem stable (γ : Γ) (z : monodromyField π) :
    σ γ z.val ∈ monodromyField π := by
  apply (IntermediateField.mem_fixedField_iff π.ker _).mpr
  intro i' hi'
  obtain ⟨i, _, hs, ha⟩ := conjugate D π N iN σ A hσ hA γ i'
  have hi : i ∈ π.ker := by
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    rw [ha, MonoidHom.mem_ker.mp hi']
    change (A γ)⁻¹ * 1 * A γ = 1
    rw [mul_one, inv_mul_cancel]
  rw [← hs, (IntermediateField.mem_fixedField_iff π.ker _).mp z.property i hi]

private def restrictAction (φ : Γ →* RingAut (GeometricClosure K))
    (hφ : ∀ γ (z : monodromyField π), φ γ z.val ∈ monodromyField π) :
    Γ →* RingAut (monodromyField π) where
  toFun γ :=
    { toFun z := ⟨φ γ z.val, hφ γ z⟩
      invFun z := ⟨φ γ⁻¹ z.val, hφ γ⁻¹ z⟩
      left_inv z := by
        apply Subtype.ext
        change φ γ⁻¹ (φ γ z.val) = z.val
        rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]
      right_inv z := by
        apply Subtype.ext
        change φ γ (φ γ⁻¹ z.val) = z.val
        rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
      map_add' x y := Subtype.ext (map_add (φ γ) x.val y.val)
      map_mul' x y := Subtype.ext (map_mul (φ γ) x.val y.val) }
  map_one' := by
    apply RingEquiv.ext
    intro z
    apply Subtype.ext
    change φ 1 z.val = z.val
    rw [map_one, RingAut.one_apply]
  map_mul' g h := by
    apply RingEquiv.ext
    intro z
    apply Subtype.ext
    change φ (g * h) z.val = φ g (φ h z.val)
    rw [map_mul, RingAut.mul_apply]

private def cocharacters : Representation ℤ Γ D.Y where
  toFun g := ((A g)⁻¹).coweightMap
  map_one' := by
    rw [map_one, inv_one]
    rfl
  map_mul' g h := by
    rw [map_mul, mul_inv_rev]
    rfl

end CameralArithmetic

open CameralArithmetic

theorem cameralArithmetic : CameralArithmeticStatement.{u,v,t} := by
  intro K _ D π _ Γ _ N _ iN σ A hσ hA
  let φ := restrictAction D π σ (stable D π N iN σ A hσ hA)
  let τ := cocharacters D A
  have hφ (γ : Γ) (z : monodromyField π) : (φ γ z).val = σ γ z.val := rfl
  have hτ (γ : Γ) (n : D.Y) : τ γ n = ((A γ)⁻¹).coweightMap n := rfl
  refine ⟨(φ, τ), ⟨hφ, hτ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i z
    apply Subtype.ext
    exact ((hφ _ z).trans (hσ i z.val)).trans
      (AlgEquiv.restrictNormalHom_apply (monodromyField π) i z).symm
  · intro i n
    exact (hτ _ n).trans (by rw [hA]; rfl)
  · intro _ h n
    exact h.comp (fun a => a⁻¹.coweightMap n)
  · intro γ
    let b := ((A γ)⁻¹).weightMap
    refine ⟨?_, ?_, ?_, ((A γ)⁻¹).weightEquiv.bijective, ?_⟩
    · intro k hk
      apply RingHom.ext
      intro x
      apply Subtype.ext
      exact DFunLike.congr_fun hk x
    · intro i'
      obtain ⟨i, he, hs, ha⟩ := conjugate D π N iN σ A hσ hA γ i'
      refine ⟨i, he, ?_, ?_⟩
      · intro z
        apply Subtype.ext
        change (φ γ (branchGalois π i z)).val =
          (branchGalois π i' (φ γ z)).val
        rw [hφ, branchGalois, AlgEquiv.restrictNormalHom_apply,
          AlgEquiv.restrictNormalHom_apply, hφ, hs]
      · intro x
        have h : (A γ)⁻¹ * (π i').val = (π i).val * (A γ)⁻¹ := by
          rw [ha, mul_assoc _ (A γ), mul_inv_cancel, mul_one]
        exact congrArg (fun a : D.datum.Aut => a.weightMap x) h
    · intro n x
      exact (((A γ)⁻¹).toLinearMap_weightEquiv x n).symm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ((A γ)⁻¹).weightMap (D.datum.root i) ∈ Q D
      rw [RootPairing.Hom.root_weightMap_apply]
      exact Submodule.subset_span ⟨_, rfl⟩
  · intro a ha
    apply Prod.ext
    · apply MonoidHom.ext
      intro γ
      apply RingEquiv.ext
      intro z
      exact Subtype.ext ((ha.1 γ z).trans (hφ γ z).symm)
    · apply MonoidHom.ext
      intro γ
      apply LinearMap.ext
      intro n
      exact (ha.2.1 γ n).trans (hτ γ n).symm

end Langlands.Ngo.Local
