import Langlands.Endoscopy.Principal.SpectralCharacter

/-! # The spectral character for a continuous dual torus automorphism -/

open SemidirectProduct

noncomputable section
namespace Langlands.Endoscopy.Principal

universe w t d v u a

/-- From the cocycle and coboundary equations of `EmbeddingVariationStatement`
to a fixed Weil class and a continuous character on the entire semidirect product. -/
def SpectralCharacterContinuousStatement : Prop :=
  ∀ {W : Type w} [Group W] [TopologicalSpace W]
    {J : Type v} [Group J] [TopologicalSpace J]
    (g : W →* MulAut J) (θJ : MulAut J) (α : W → Subgroup.center J), Continuous α →
    (∀ s r, (α (s * r) : J) = (α s : J) * g s (α r)) →
    (∃ z : Subgroup.center J, ∀ s, (α s : J)⁻¹ * θJ (α s) = (z : J)⁻¹ * g s z) →
    ∀ {T : Type t} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
      (τ : W →* MulAut T) (θT : MulAut T) (e : T ≃ₜ* Subgroup.center J),
      Continuous θT →
      (∀ s t, (e (τ s t) : J) = g s (e t)) → (∀ t, (e (θT t) : J) = θJ (e t)) →
    ∀ {D : Type d} [CommGroup D] [TopologicalSpace D]
      (θD : MulAut D) (R : TorusReciprocity τ D), ThetaNatural τ θT θD R →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] (q : G →* D), Continuous q →
    ∀ (θ : MulAut G), (∀ δ, q (θ δ) = θD (q δ)) →
    ∀ {A : Type a} [Group A] [TopologicalSpace A] [DiscreteTopology A]
      (φ : A →* MulAut G) (a : A), GeneratesTwist φ a θ →
    ∃ β γ : weilCycles τ, (∀ s, e (β.val s) = α s) ∧ (∀ s, γ.val s = θT (β.val s)) ∧
      weilClass τ γ = weilClass τ β ∧
      let χD := (R (weilClass τ β)).toMonoidHom
      let χ := χD.comp q
      (∀ d, χD (θD d) = χD d) ∧ Continuous χD ∧ Continuous χ ∧
      (∀ δ, χ (θ δ) = χ δ) ∧
      ∃ h : ∀ b δ, χD (q (φ b δ)) = χD (q δ),
        let χ' := cosetCharacter (φ := φ) q χD h
        Continuous χ' ∧ χ'.comp inl = χ ∧ χ' (inr a) = 1 ∧
          ∀ δ : G, χ' (inl (φ := φ) δ * inr (φ := φ) a) = χD (q δ)

end Langlands.Endoscopy.Principal
