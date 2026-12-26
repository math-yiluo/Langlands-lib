import Langlands.Stabilization.Singular.CentreTransport

/-! # Transport of the dual-centre factors along an equivalence of character modules -/

noncomputable section

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory Endoscopy.LocalDuality Coefficient Galois ProfiniteCohomology
  GaloisCohomology

set_option autoImplicit false

section Components

variable {Γ : Type} [Group Γ] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}

/-- Pullback of fixed characters along an equivalence, with inverse the pullback along the
inverse equivalence. -/
def fixedDualPullbackEquiv (L : ρ.Equiv τ) : fixedDual τ ≃* fixedDual ρ :=
  MonoidHom.toMulEquiv (fixedDualPullback L.toIntertwiningMap)
    (fixedDualPullback L.symm.toIntertwiningMap)
    (MonoidHom.ext fun κ => Subtype.ext <| MonoidHom.ext fun x => by
      change κ.val (Multiplicative.ofAdd (L (L.symm (Multiplicative.toAdd x)))) = κ.val x
      rw [L.apply_symm_apply, ofAdd_toAdd])
    (MonoidHom.ext fun κ => Subtype.ext <| MonoidHom.ext fun x => by
      change κ.val (Multiplicative.ofAdd (L.symm (L (Multiplicative.toAdd x)))) = κ.val x
      rw [L.symm_apply_apply, ofAdd_toAdd])

/-- The pullback homeomorphism carries the identity component onto the identity component. -/
theorem map_connectedComponentOfOne_fixedDualPullbackEquiv (L : ρ.Equiv τ) :
    (Subgroup.connectedComponentOfOne (fixedDual τ)).map
        (fixedDualPullbackEquiv L : fixedDual τ →* fixedDual ρ) =
      Subgroup.connectedComponentOfOne (fixedDual ρ) := by
  apply le_antisymm
  · rintro _ ⟨κ, hκ, rfl⟩
    have h := (continuous_fixedDualPullback L.toIntertwiningMap).image_connectedComponent_subset
      (1 : fixedDual τ) ⟨κ, hκ, rfl⟩
    rw [map_one] at h
    exact h
  · intro κ hκ
    refine ⟨fixedDualPullback L.symm.toIntertwiningMap κ, ?_, ?_⟩
    · have h :=
        (continuous_fixedDualPullback L.symm.toIntertwiningMap).image_connectedComponent_subset
          (1 : fixedDual ρ) ⟨κ, hκ, rfl⟩
      rw [map_one] at h
      exact h
    · exact (fixedDualPullbackEquiv L).apply_symm_apply κ

/-- The induced isomorphism of component groups. -/
def componentsEquiv (L : ρ.Equiv τ) : Components τ ≃* Components ρ :=
  QuotientGroup.congr _ _ (fixedDualPullbackEquiv L)
    (map_connectedComponentOfOne_fixedDualPullbackEquiv L)

/-- On a component, `componentsEquiv` is the component of the pulled back character. -/
theorem componentsEquiv_component (L : ρ.Equiv τ) (z : fixedDual τ) :
    componentsEquiv L (component τ z) = component ρ (fixedDualPullback L.toIntertwiningMap z) :=
  rfl

end Components

section Characters

variable {F : Type} [Field F] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Gal(AlgebraicClosure F/F) M}
  {τ : Representation ℤ Gal(AlgebraicClosure F/F) N}

/-- Precomposition with an equivalence of character modules, on complex characters. -/
def characterPullback (L : ρ.Equiv τ) :
    (N →ₗ[ℤ] Additive ℂˣ) ≃ₗ[ℤ] (M →ₗ[ℤ] Additive ℂˣ) where
  toFun z := z.comp L.toIntertwiningMap.toLinearMap
  invFun z := z.comp L.symm.toIntertwiningMap.toLinearMap
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' a z := LinearMap.smul_comp a z _
  left_inv z := LinearMap.ext fun x => by
    change z (L (L.symm x)) = z x
    rw [L.apply_symm_apply]
  right_inv z := LinearMap.ext fun x => by
    change z (L.symm (L x)) = z x
    rw [L.symm_apply_apply]

/-- Precomposition with `L` is equivariant for the contragredient actions. -/
def centreRepEquiv (L : ρ.Equiv τ) :
    (τ.linHom (Representation.trivial ℤ _ (Additive ℂˣ))).Equiv
      (ρ.linHom (Representation.trivial ℤ _ (Additive ℂˣ))) :=
  Representation.Equiv.mk (characterPullback L) (fun g => LinearMap.ext fun z =>
    LinearMap.ext fun x => by
    change z (τ g⁻¹ (L.toIntertwiningMap x)) = z (L.toIntertwiningMap (ρ g⁻¹ x))
    rw [L.toIntertwiningMap.isIntertwining])

end Characters

section Sha

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- A map of coefficients preserves vanishing of a class at one place. -/
theorem localCohomologyMap_coeffMap_eq_zero {Kv Ωv : Type} [Field Kv] [Field Ωv] [Algebra K Kv]
    [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv] (j : Ω →ₐ[K] Ωv)
    {A B : Rep ℤ Gal(Ω/K)} [IsSmoothRep A] [IsSmoothRep B] (f : A ⟶ B) {n : ℕ}
    {x : cohomology A n} (hx : (localCohomologyMap Kv j A n).hom x = 0) :
    (localCohomologyMap Kv j B n).hom ((coeffMap f n).hom x) = 0 := by
  unfold localCohomologyMap at hx ⊢
  rw [map_coeffMap, Category.comp_id,
    ← Category.id_comp ((Rep.resFunctor (decompositionHom Kv j : Gal(Ωv/Kv) →* Gal(Ω/K))).map f),
    ← map_comp_coeffMap, ModuleCat.comp_apply, hx, map_zero]

variable [NumberField K] (ι : PlaceEmbeddings K Ω)

/-- A map of coefficients preserves the classes vanishing at every finite and real place. -/
theorem coeffMap_mem_absoluteSha {A B : Rep ℤ Gal(Ω/K)} [IsSmoothRep A] [IsSmoothRep B]
    (f : A ⟶ B) {n : ℕ} {x : cohomology A n} (hx : x ∈ absoluteSha ι A n) :
    (coeffMap f n).hom x ∈ absoluteSha ι B n := by
  rw [mem_absoluteSha] at hx ⊢
  exact ⟨fun v => localCohomologyMap_coeffMap_eq_zero _ f (hx.1 v),
    fun w hw => localCohomologyMap_coeffMap_eq_zero _ f (hx.2 w hw)⟩

/-- An isomorphism of coefficients identifies the groups of locally trivial classes. -/
def absoluteShaEquiv {A B : Rep ℤ Gal(Ω/K)} [IsSmoothRep A] [IsSmoothRep B] (c : A ≅ B)
    (n : ℕ) : absoluteSha ι A n ≃+ absoluteSha ι B n where
  toFun a := ⟨(coeffMap c.hom n).hom a.val, coeffMap_mem_absoluteSha ι c.hom a.property⟩
  invFun b := ⟨(coeffMap c.inv n).hom b.val, coeffMap_mem_absoluteSha ι c.inv b.property⟩
  left_inv a := Subtype.ext (by
    change (coeffMap c.inv n).hom ((coeffMap c.hom n).hom a.val) = a.val
    rw [← ModuleCat.comp_apply, ← coeffMap_comp, c.hom_inv_id, coeffMap_id, ModuleCat.id_apply])
  right_inv b := Subtype.ext (by
    change (coeffMap c.hom n).hom ((coeffMap c.inv n).hom b.val) = b.val
    rw [← ModuleCat.comp_apply, ← coeffMap_comp, c.inv_hom_id, coeffMap_id, ModuleCat.id_apply])
  map_add' a b := Subtype.ext (map_add (coeffMap c.hom n).hom a.val b.val)

end Sha

/-- An equivalence of character modules identifies the component groups and the
localization kernels by pullback, and preserves `tauOne`. -/
theorem centreTransport : CentreTransportStatement := by
  intro F _ _ M N _ _ ρ τ hρ hτ L
  have : IsSmoothRep (centreRep ρ) := centreRep_smooth ρ hρ
  have : IsSmoothRep (centreRep τ) := centreRep_smooth τ hτ
  let c : centreRep τ ≅ centreRep ρ := Rep.mkIso (centreRepEquiv L)
  let e : ↥(kerOne τ hτ) ≃+ ↥(kerOne ρ hρ) := absoluteShaEquiv (PlaceEmbeddings.standard F) c 1
  refine ⟨⟨componentsEquiv L, componentsEquiv_component L⟩, ⟨c, e, fun z => rfl, fun a => rfl⟩, ?_⟩
  unfold tauOne
  rw [Nat.card_congr (componentsEquiv L).toEquiv, Nat.card_congr e.toEquiv]

end Langlands.Stabilization.Singular
