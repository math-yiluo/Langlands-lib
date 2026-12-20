import Langlands.Endoscopy.Weighted.PairedParameter
import Langlands.Endoscopy.Weighted.PairedOrbitProof
import Langlands.Endoscopy.Weighted.RegularOrbitProof
import Langlands.Endoscopy.Weighted.StableParameterProof

/-! # Restriction to regular parameters and compatibility with tame descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u v w

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type w} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : UnramifiedQuotient F Γ} {h : ToralUnits ψ (SeparableClosure F)}
  {k : Type v} [Field k] [Finite k] {C : FieldFrame k F} {E : TameFrame C}
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ}

/-- Equivariance on orbits without a grading on the field of values. -/
theorem MapsToralOrbits.fixed_iff {K : Type*} [Field K] {hK : ToralUnits ψ K}
    {t : ToralOrbit A M.first K ≃ ToralOrbit B M.second K}
    (ht : MapsToralOrbits M hK t) (γ : Γ) (s : K →ₗ[ℤ] K) (o : ToralOrbit A M.first K) :
    o.IsFixedBy (ρ.first γ).weightEquiv s ↔ (t o).IsFixedBy (ρ.second γ).weightEquiv s := by
  unfold ToralOrbit.IsFixedBy
  rw [(toralTransport ψ K hK).surjective.forall]
  apply forall_congr'
  intro X
  have e : t (toralOrbit M.first (changePoint (ρ.first γ).weightEquiv s X)) =
      toralOrbit M.second (changePoint (ρ.second γ).weightEquiv s (toralTransport ψ K hK X)) := by
    rw [ht]
    have hw : toralTransport ψ K hK (weylPoint (ρ.first γ).weightEquiv X) =
        weylPoint (ρ.second γ).weightEquiv (toralTransport ψ K hK X) :=
      toralTransport_comp hK X _ _ (compatible_inv (ρ.compat γ).2.2.1)
    unfold changePoint
    rw [toralTransport_postcomp hK hK, hw]
  rw [← ht, ← e, t.injective.eq_iff, t.injective.eq_iff]

/-- The map on the full rational regular locus uses no tame field assumptions. -/
theorem mapsRegularParameters_unique (M : LeviPair ρ) (π : UnramifiedQuotient F Γ)
    (h : ToralUnits ψ (SeparableClosure F)) : ∃! j, MapsRegularParameters M π h j := by
  obtain ⟨t, ht⟩ := (mapsToralOrbits_unique M h).exists
  refine ⟨t.subtypeEquiv (fun o => and_congr (ht.regular_iff o)
    (forall_congr' fun g => ht.fixed_iff (π.proj g) (galoisValues g) o)), ?_, ?_⟩
  · intro b X hx
    exact (ht X).symm.trans (congrArg t hx)
  · intro j hj
    apply Equiv.ext
    intro b
    apply Subtype.ext
    obtain ⟨X, hx⟩ := toralOrbit_surjective M.first b.val
    exact (hj b X hx).symm.trans ((ht X).symm.trans (congrArg t hx))

theorem IdentifiesParameters.symm_val {D : BasedDatum} {S : Set D.I}
    {r : Γ →* D.datum.Aut}
    {e : TameRegularParameter E (r.comp π₀) S ≃ RegularParameter π r S}
    (he : IdentifiesParameters E π π₀ r S e) (b) :
    E.geometricOrbit (e.symm b).val = b.val :=
  (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply b))

/-- The tame orbit of the transported parameter is the transport of its tame orbit. -/
theorem MapsRegularParameters.tame_val {hT : ToralUnits ψ E.tameField}
    {j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second}
    {t : ToralOrbit A M.first E.tameField ≃ ToralOrbit B M.second E.tameField}
    (hj : MapsRegularParameters M π h j) (ht : MapsToralOrbits M hT t)
    {e₁ e₂} (he₁ : IdentifiesParameters E π π₀ ρ.first M.first e₁)
    (he₂ : IdentifiesParameters E π π₀ ρ.second M.second e₂) (b) :
    (e₂.symm (j b)).val = t (e₁.symm b).val := by
  apply E.geometricOrbit_injective
  rw [he₂.symm_val]
  obtain ⟨X, hx⟩ := toralOrbit_surjective M.first (e₁.symm b).val
  have hX : toralOrbit M.first (E.geometricPoint X) = b.val :=
    (congrArg E.geometricOrbit hx).trans (he₁.symm_val b)
  rw [← hj b _ hX, ← hx, ht]
  exact congrArg (toralOrbit M.second) (toralTransport_postcomp hT h
    (E.tameField.val.toLinearMap.restrictScalars ℤ) X)

/-- Descent, integrality and the full label relation for the nonstandard equivalence. -/
theorem pairedParameter {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ) (h : ToralUnits ψ (SeparableClosure F))
    {k : Type v} [Field k] [Finite k] {C : FieldFrame k F} {E : TameFrame C}
    (P : TameGrading E) (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (hT : ToralUnits ψ E.tameField) (hk : ToralUnits ψ (AlgebraicClosure k)) :
    PairedParameterStatement ρ M π h P π₀ hT hk := by
  refine ⟨mapsRegularParameters_unique M π h, ?_⟩
  intro j t f hj ht hf
  obtain ⟨_, hi, ho, hz⟩ := regularOrbit ρ M P.graded hT hk t f ht hf
  refine ⟨fun o => ?_, fun z => ?_, ?_⟩
  · exact forall_congr' fun τ => forall_congr' fun σ =>
      forall_congr' fun _ => ho (π₀ τ.gamma) (tameValues (B := E) σ) o
  · exact forall_congr' fun τ => hz (π₀ τ.gamma) τ.onGrade z
  intro e₁ e₂ he₁ he₂ b
  have hb := hj.tame_val ht he₁ he₂ b
  refine ⟨hb, ?_, fun z => ?_⟩
  · have h₁ := he₁.integral_iff P (e₁.symm b)
    have h₂ := he₂.integral_iff P (e₂.symm (j b))
    rw [Equiv.apply_symm_apply] at h₁
    rw [Equiv.apply_symm_apply, hb] at h₂
    exact h₁.trans ((hi 0 _).trans h₂.symm)
  · rw [hb]
    exact orbitLabel_iff P.graded ht hf _ z

end Langlands.Endoscopy.Weighted
