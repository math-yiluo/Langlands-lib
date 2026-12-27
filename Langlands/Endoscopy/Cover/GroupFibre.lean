import Langlands.Endoscopy.Cover.AlignedComparison
import Langlands.Endoscopy.Cover.ChoiceComparison

/-! # The prime factor on a group fibre -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory
open scoped Classical

universe u v w z l

/-- Transfer the root formula to a group cover at a fixed torus point, extending
by zero off its fibre. The cartesian square supplies the torus lift. -/
def groupPrimeAt {S A B : Type u} [Group S] [Group A] [Group B] [TopologicalSpace S]
    [TopologicalSpace B] {H : Type v} {Y : Type w} [Group H] [Group Y] [TopologicalSpace Y]
    (R : GroupExtension (rootsOfUnity 2 ℂ) A S) (X : GroupExtension (rootsOfUnity 2 ℂ) B S)
    (C : GroupExtension (rootsOfUnity 2 ℂ) Y H) (d : S →* H) (a : B →* Y)
    (ha : CartesianCover C X d a) (t : S) (pin : A → ℂ)
    (I : Pullback R.rightHom X.rightHom →* ℂˣ) (ε : ℂ) (y : Y) : ℂ :=
  if hy : C.rightHom y = d t then
    primeOnTorus R X pin I ε (ha.2.choose.symm ⟨(y,t),hy⟩)
  else 0

/-- At a compared position, the group formula works simultaneously for every
auxiliary extension and ordinary twist of the splitting character. -/
def GroupFibreStatement : Prop :=
  ∀ {Γ M W S V B : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    [Group W] [TopologicalSpace W] [CommGroup S] [TopologicalSpace S] [Group V]
    [Group B] [TopologicalSpace B] {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ}
    {tr tx tG tH : TwoCocycle ρ} (r : ParameterCochain tr q) (u₀ : ParameterCochain tx q)
    (j : AnalyticDual ρ →* B) (g : weilPullback tG q →ₜ* B) (h : weilPullback tH q →ₜ* B)
    (E : GroupExtension (rootsOfUnity 2 ℂ) V S) (θ : V →* ℂˣ) (t : S) (pin : V → ℂ) (Δ : ℂ)
    (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q), ComparesAtPosition r u₀ j g h E θ t pin Δ L hL hd →
    ∀ (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity 2 ℂ),
      Represents ρ x tr → Represents ρ y tx →
      let U := universalTorusExtension ρ q L hL hd
      let R := torusExtension ρ q L hL hd x
      let X := torusExtension ρ q L hL hd y
      let i := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
      let m := toFinitePushout U (universalTorusCentral ρ q L hL hd) y
      let v₀ := pullbackLift R.rightHom X.rightHom i m rfl
      let pos := fun I => ∀ a b (k : ParameterCochain (tr / tx) q),
        HasSectionRatio j g h a b k → HasRelativeParameter R X v₀ k I
      (∃! χ, HasFiniteParameter R i r χ) ∧ (∃! I, pos I) ∧
      ∀ χ, HasFiniteParameter R i r χ →
        (∃! e, IdentifiesCharacters R E χ.val.toMonoidHom θ e) ∧
        ∀ e, IdentifiesCharacters R E χ.val.toMonoidHom θ e →
        ∀ I, pos I →
        let sign := (rootsOfUnity 2 ℂ).subtype
        IsPrimeOnTorus R X (pin ∘ e) I.toMonoidHom sign 1 ∧
        ∀ {H : Type v} {Y : Type w} [Group H] [Group Y] [TopologicalSpace Y]
          (C : GroupExtension (rootsOfUnity 2 ℂ) Y H) (d : S →* H)
          (a : _ →ₜ* Y) (ha : CartesianCover C X d a.toMonoidHom)
          (μ : GenuineCharacter C.inl) (φ : GenuineCharacter X.inl),
          φ.val = μ.val.comp a → HasFiniteParameter X m u₀ φ →
          ∀ ε : ℂ,
          let dx := groupPrimeAt R X C d a.toMonoidHom ha t (pin ∘ e) I.toMonoidHom ε
          dx ∈ antiGenuineSpace C sign ∧
          (∀ p : Pullback R.rightHom X.rightHom, X.rightHom p.val.2 = t →
            dx (a p.val.2) = ε * (pin (e p.val.1))⁻¹ * (I p : ℂ)) ∧
          (∀ b, C.rightHom b = d t → ε * Δ = dx b * (μ.val b : ℂ)) ∧
          ∀ {Z : Type z} {D : Type l} [Group Z] [Group D]
            (P : GroupExtension Z D H) (lam : Z →* ℂˣ) (ν : D →* ℂˣ),
            ν.comp P.inl = lam⁻¹ →
            let μ₁ := comparisonTwist C P μ.val.toMonoidHom ν
            IsComparingCharacter C P sign lam μ₁ ∧
            ∀ p : Pullback C.rightHom P.rightHom, P.rightHom p.val.2 = d t →
              ε * Δ * (ν p.val.2 : ℂ) = dx p.val.1 * (μ₁ p : ℂ) ∧
              ∀ k, ε * Δ * (ν (P.inl k * p.val.2) : ℂ) =
                (((lam k)⁻¹ : ℂˣ) : ℂ) * (dx p.val.1 * (μ₁ p : ℂ))

end Langlands.Endoscopy.Cover
