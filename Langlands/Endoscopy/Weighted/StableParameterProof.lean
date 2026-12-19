import Langlands.Endoscopy.Weighted.StableParameter
import Langlands.Endoscopy.Weighted.TameRepresentativeProof

/-! # Restriction and extension for the fixed orbit tests -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard LocalGalois.Separable

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {k : Type v} [Field k] [Finite k] {C : FieldFrame k F}
  {D : BasedDatum} {S : Set D.I} {Γ : Type w} [Group Γ] [Finite Γ]

theorem TameFrame.representative (E : TameFrame C) (o : ToralOrbit D S E.tameField)
    {X : ToralPoint D (SeparableClosure F)} (hx : toralOrbit S X = E.geometricOrbit o) :
    ∃ Y, toralOrbit S Y = o ∧ E.geometricPoint Y = X := by
  obtain ⟨Z, rfl⟩ := toralOrbit_surjective S o
  change toralOrbit S X = toralOrbit S (E.geometricPoint Z) at hx
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp hx.symm
  exact ⟨weylPoint w Z, (toralOrbit_eq_iff.mpr ⟨w, hw, rfl⟩).symm, he⟩

theorem TameFrame.fixed_iff (E : TameFrame C) (o : ToralOrbit D S E.tameField)
    (a : D.X ≃ₗ[ℤ] D.X) (g : Gal(SeparableClosure F/F)) (σ : Gal(E.tameField/F))
    (hg : ∀ x : E.tameField, g x.val = (σ x).val) :
    o.IsFixedBy a (tameValues (B := E) σ) ↔
      (E.geometricOrbit o).IsFixedBy a (galoisValues g) := by
  have he (Y : ToralPoint D E.tameField) :
      E.geometricOrbit (toralOrbit S (changePoint a (tameValues (B := E) σ) Y)) =
        toralOrbit S (changePoint a (galoisValues g) (E.geometricPoint Y)) := by
    change toralOrbit S (E.geometricPoint _) = _
    apply congrArg (toralOrbit S)
    exact LinearMap.ext fun x => (hg (Y (a.symm x))).symm
  constructor
  · intro h X hx
    obtain ⟨Y, hy, rfl⟩ := E.representative o hx
    rw [← he, h Y hy]
  · intro h Y hy
    apply E.geometricOrbit_injective
    rw [he]
    exact h _ (congrArg E.geometricOrbit hy)

theorem TameFrame.stable_iff (E : TameFrame C) (π : UnramifiedQuotient F Γ)
    (π₀ : Gal(AlgebraicClosure k/k) →* Γ) (ρ : Γ →* D.datum.Aut)
    (hm : E.MatchesQuotient π.proj π₀) [Normal F E.tameField]
    (hc : ∀ σ : Gal(E.tameField/F), ∃ τ : TameOperator k, τ.Realizes E σ)
    (o : ToralOrbit D S E.tameField) :
    o.Stable (ρ.comp π₀) E ↔ ∀ g : Gal(SeparableClosure F/F),
      (E.geometricOrbit o).IsFixedBy (ρ (π.proj g)).weightEquiv (galoisValues g) := by
  let r : Gal(SeparableClosure F/F) →* Gal(E.tameField/F) :=
    AlgEquiv.restrictNormalHom E.tameField
  have hr (g : Gal(SeparableClosure F/F)) (x : E.tameField) :
      g x.val = (r g x).val := (AlgEquiv.restrictNormalHom_apply E.tameField g x).symm
  constructor
  · intro h g
    obtain ⟨τ, ht⟩ := hc (r g)
    rw [hm g τ (r g) ht (hr g)]
    exact (E.fixed_iff o _ g (r g) (hr g)).mp (h τ (r g) ht)
  · intro h τ σ ht
    have hs : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (SeparableClosure F)
    obtain ⟨g, rfl⟩ := hs σ
    have hg := h g
    rw [hm g τ _ ht (hr g)] at hg
    exact (E.fixed_iff o _ g (r g) (hr g)).mpr hg

theorem IdentifiesParameters.integral_iff {E : TameFrame C} {π : UnramifiedQuotient F Γ}
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {ρ : Γ →* D.datum.Aut}
    {e : TameRegularParameter E (ρ.comp π₀) S ≃ RegularParameter π ρ S}
    (he : IdentifiesParameters E π π₀ ρ S e) (P : TameGrading E) (a) :
    (e a).Integral ↔ a.val.InPiece P.graded 0 := by
  obtain ⟨Y, hy⟩ := toralOrbit_surjective S a.val
  rw [← hy]
  apply (e a).integral_iff_inPiece P Y
  exact (congrArg E.geometricOrbit hy).trans (he a).symm

theorem stableParameter {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {k : Type v} [Field k] [Finite k] {C : FieldFrame k F}
    (E : TameFrame C) {Γ : Type w} [Group Γ] [Finite Γ] (π : UnramifiedQuotient F Γ)
    (π₀ : Gal(AlgebraicClosure k/k) →* Γ) {D : BasedDatum}
    (ρ : Γ →* D.datum.Aut) (S : Set D.I) :
    StableParameterStatement E π π₀ ρ S := by
  intro hm hn hc
  have hs := E.stable_iff (S := S) π π₀ ρ hm hc
  refine ⟨hs, fun hW hp ht => ⟨?_, fun _ he => he.integral_iff⟩⟩
  let f : TameRegularParameter E (ρ.comp π₀) S → RegularParameter π ρ S := fun a =>
    ⟨E.geometricOrbit a.val, by
      obtain ⟨Y, hy, hY⟩ := a.property.1
      refine ⟨E.geometricPoint Y, congrArg E.geometricOrbit hy, fun i hi => hY i ?_⟩
      exact Subtype.ext hi, (hs a.val).mp a.property.2⟩
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (E.geometricOrbit_injective (congrArg Subtype.val h)), ?_⟩
    intro b
    obtain ⟨o, ⟨ho, hr⟩, _⟩ :=
      ((tameRepresentative E π ρ S).2 hW b).2.2 hp ht |>.2
    exact ⟨⟨o, hr, (hs o).mpr (by rw [ho]; exact b.property.2)⟩, Subtype.ext ho⟩
  refine ⟨Equiv.ofBijective f hb, fun _ => rfl, fun e he => ?_⟩
  exact Equiv.ext fun a => Subtype.ext (he a)

end Langlands.Endoscopy.Weighted
