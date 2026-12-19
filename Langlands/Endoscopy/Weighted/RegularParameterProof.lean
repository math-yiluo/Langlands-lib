import Langlands.Endoscopy.Weighted.RegularParameter

/-! # The rational projection between twisted Levi parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard LocalGalois.Separable

universe u v

section Orbits

variable {D : BasedDatum} {K : Type*} [Field K]

/-- Levi Weyl groups grow with the set of roots. -/
theorem leviWeyl_mono {S' S : Set D.I} (h : S' ⊆ S) : leviWeyl D S' ≤ leviWeyl D S :=
  Subgroup.closure_mono (Set.image_mono h)

/-- Equal orbits for a smaller Levi Weyl group stay equal for a larger one. -/
theorem toralOrbit_eq_of_subset {S' S : Set D.I} (h : S' ⊆ S) {X Y : ToralPoint D K}
    (hXY : toralOrbit S' X = toralOrbit S' Y) : toralOrbit S X = toralOrbit S Y := by
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp hXY
  exact toralOrbit_eq_iff.mpr ⟨w, leviWeyl_mono h hw, rfl⟩

/-- An element of the Levi Weyl group does not change the orbit. -/
theorem toralOrbit_weylPoint {S : Set D.I} {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D S)
    (X : ToralPoint D K) : toralOrbit S (weylPoint w X) = toralOrbit S X :=
  (toralOrbit_eq_iff.mpr ⟨w, hw, rfl⟩).symm

/-- An automorphism of the root datum conjugates the reflection in a root to the
reflection in the permuted root. -/
theorem weightEquiv_mul_reflection_mul_inv (g : D.datum.Aut) (i : D.I) :
    g.weightEquiv * D.datum.reflection i * g.weightEquiv⁻¹ =
      D.datum.reflection (g.indexEquiv i) := by
  ext x
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, LinearEquiv.coe_inv,
    RootPairing.Equiv.weightEquiv_reflection, LinearEquiv.apply_symm_apply]

/-- An automorphism of the root datum preserving `S` normalizes the Levi Weyl group. -/
theorem conj_mem_leviWeyl {S : Set D.I} (g : D.datum.Aut) (hS : g.indexEquiv '' S = S)
    {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D S) :
    g.weightEquiv * w * g.weightEquiv⁻¹ ∈ leviWeyl D S := by
  have hle : leviWeyl D S ≤ (leviWeyl D S).comap (MulAut.conj g.weightEquiv).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      weightEquiv_mul_reflection_mul_inv]
    refine Subgroup.subset_closure ⟨g.indexEquiv i, ?_, rfl⟩
    rw [← hS]
    exact Set.mem_image_of_mem _ hi
  have := hle hw
  rwa [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this

/-- Changing a Weyl translate of a point is the conjugate Weyl translate of the
changed point. -/
theorem changePoint_weylPoint (a w : D.X ≃ₗ[ℤ] D.X) (s : K →ₗ[ℤ] K) (X : ToralPoint D K) :
    changePoint a s (weylPoint w X) = weylPoint (a * w * a⁻¹) (changePoint a s X) := by
  have h : a * w * a⁻¹ * a = a * w := inv_mul_cancel_right _ _
  calc changePoint a s (weylPoint w X) = s.comp (weylPoint (a * w) X) := rfl
    _ = s.comp (weylPoint (a * w * a⁻¹ * a) X) := by rw [h]
    _ = weylPoint (a * w * a⁻¹) (changePoint a s X) := rfl

/-- A product of lattice automorphisms acts through its left factor after the change. -/
theorem changePoint_mul (c a : D.X ≃ₗ[ℤ] D.X) (s : K →ₗ[ℤ] K) (X : ToralPoint D K) :
    changePoint (c * a) s X = weylPoint c (changePoint a s X) := rfl

/-- A change of points through a normalizing lattice automorphism is well defined
on Levi Weyl orbits. -/
theorem toralOrbit_changePoint {S : Set D.I} {a : D.X ≃ₗ[ℤ] D.X}
    (ha : ∀ w ∈ leviWeyl D S, a * w * a⁻¹ ∈ leviWeyl D S) (s : K →ₗ[ℤ] K)
    {X Y : ToralPoint D K} (h : toralOrbit S X = toralOrbit S Y) :
    toralOrbit S (changePoint a s X) = toralOrbit S (changePoint a s Y) := by
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp h
  rw [changePoint_weylPoint, toralOrbit_weylPoint (ha w hw)]

/-- The orbit, under the Levi Weyl group of `S`, of a chosen representative. -/
def coarseOrbit (S : Set D.I) {S' : Set D.I} (o : ToralOrbit D S' K) : ToralOrbit D S K :=
  toralOrbit S (toralOrbit_surjective S' o).choose

/-- For `S' ⊆ S` every representative gives the same coarser orbit. -/
theorem toralOrbit_eq_coarseOrbit {S' S : Set D.I} (h : S' ⊆ S) {o : ToralOrbit D S' K}
    {X : ToralPoint D K} (hX : toralOrbit S' X = o) : toralOrbit S X = coarseOrbit S o :=
  toralOrbit_eq_of_subset h (hX.trans (toralOrbit_surjective S' o).choose_spec.symm)

end Orbits

section Parameters

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ ρ' : Γ →* D.datum.Aut} {S S' : Set D.I}

/-- The coarser orbit of a rational regular parameter is again a rational regular
parameter, when `ρ` preserves `S` and `ρ'` differs from `ρ` by the Levi Weyl group. -/
def RegularParameter.project (hS' : S' ⊆ S) (hρ : ∀ γ, (ρ γ).indexEquiv '' S = S)
    (hρ' : ∀ γ, (ρ' γ).weightEquiv * (ρ γ).weightEquiv⁻¹ ∈ leviWeyl D S)
    (b : RegularParameter π ρ' S') : RegularParameter π ρ S :=
  ⟨coarseOrbit S b.val, by
    obtain ⟨X, hX, hreg⟩ := b.2.1
    exact ⟨X, toralOrbit_eq_coarseOrbit hS' hX, hreg⟩, by
    intro σ Y hY
    obtain ⟨X, hX⟩ := toralOrbit_surjective S' b.val
    have hXS := toralOrbit_eq_coarseOrbit hS' hX
    have hfix := b.2.2 σ X hX
    have hc := hρ' (π.proj σ)
    have ha : ∀ w ∈ leviWeyl D S, (ρ (π.proj σ)).weightEquiv * w *
        (ρ (π.proj σ)).weightEquiv⁻¹ ∈ leviWeyl D S :=
      fun w hw => conj_mem_leviWeyl _ (hρ _) hw
    have hmul : (ρ' (π.proj σ)).weightEquiv * (ρ (π.proj σ)).weightEquiv⁻¹ *
        (ρ (π.proj σ)).weightEquiv = (ρ' (π.proj σ)).weightEquiv := inv_mul_cancel_right _ _
    rw [toralOrbit_changePoint ha _ (hY.trans hXS.symm), ← toralOrbit_weylPoint hc,
      ← changePoint_mul, hmul, ← hXS]
    exact toralOrbit_eq_of_subset hS' (hfix.trans hX.symm)⟩

/-- The coarser orbit map has the defining property of a parameter projection. -/
theorem RegularParameter.isParameterProjection_project (hS' : S' ⊆ S)
    (hρ : ∀ γ, (ρ γ).indexEquiv '' S = S)
    (hρ' : ∀ γ, (ρ' γ).weightEquiv * (ρ γ).weightEquiv⁻¹ ∈ leviWeyl D S) :
    IsParameterProjection (RegularParameter.project (π := π) hS' hρ hρ') :=
  fun _ _ hX => toralOrbit_eq_coarseOrbit hS' hX

end Parameters

-- The binders repeat those of `ParameterProjectionStatement`, with the same universes.
/-- The projection from the endoscopic Levi quotient exists, is unique and detects
integrality. -/
theorem parameterProjection {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} (π : UnramifiedQuotient F Γ) (ρ ρ' : Γ →* D.datum.Aut)
    (S S' : Set D.I) : ParameterProjectionStatement π ρ ρ' S S' := by
  intro hS' hρ hρ'
  have hp := RegularParameter.isParameterProjection_project (π := π) hS' hρ hρ'
  refine ⟨⟨RegularParameter.project hS' hρ hρ', hp, fun q hq => funext fun b => ?_⟩, ?_⟩
  · obtain ⟨X, hX⟩ := toralOrbit_surjective S' b.val
    exact Subtype.ext ((hq b X hX).symm.trans (hp b X hX))
  · intro p hp' b
    obtain ⟨X, hX⟩ := toralOrbit_surjective S' b.val
    rw [(p b).integral_iff (hp' b X hX), b.integral_iff hX]

end Langlands.Endoscopy.Weighted
