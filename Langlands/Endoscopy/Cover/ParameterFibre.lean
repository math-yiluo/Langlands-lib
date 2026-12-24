import Langlands.Endoscopy.Cover.FibreComparison
import Langlands.Endoscopy.Cover.ZPairTorus

/-! # Comparing the split and auxiliary parameters on a prime fibre -/

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u

/-- Compare the two comparing characters and both prime values. Here `ν` is the
ordinary character of the ratio of the auxiliary and pulled-back split corrections. -/
def ComparedFibre {S A B Z Y : Type u} [Group S] [Group A] [Group B] [Group Z] [Group Y]
    (R : GroupExtension (rootsOfUnity 2 ℂ) A S) (X : GroupExtension (rootsOfUnity 2 ℂ) B S)
    (P : GroupExtension Z Y S) (t : S) (pin : A → ℂ) (Δ : ℂ) (lam : Z →* ℂˣ)
    (I : Pullback R.rightHom X.rightHom →* ℂˣ) (μ : B →* ℂˣ)
    (μ₁ : Pullback X.rightHom P.rightHom →* ℂˣ) (ν : Y →* ℂˣ) : Prop :=
  let dx := primeOnTorus R X pin I 1
  IsPrimeOnTorus R X pin I (rootsOfUnity 2 ℂ).subtype 1 ∧
  IsComparingCharacter X P (rootsOfUnity 2 ℂ).subtype lam μ₁ ∧
  (∀ z, ν (P.inl z) = (lam z)⁻¹) ∧
  (∀ p : Pullback X.rightHom P.rightHom, μ₁ p = μ p.val.1 * ν p.val.2) ∧
  (∀ b, X.rightHom b = t → Δ = dx b * (μ b : ℂ)) ∧
  ∀ p : Pullback X.rightHom P.rightHom, P.rightHom p.val.2 = t →
    Δ * (ν p.val.2 : ℂ) = dx p.val.1 * (μ₁ p : ℂ)

/-- Pass from the relative, root and splitting cochains to the two comparisons.
The ordinary parameter agreement is required only up to a torus boundary. -/
def ParameterFibreStatement : Prop :=
  RelativeCharacterStatement.{u,u,u} → WeilEvaluationStatement.{u,u,u} →
  ∀ {Γ M N W : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    [Group W] [TopologicalSpace W] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : Representation.IntertwiningMap τ ρ) (q : W →ₜ* Γ)
    {S S₁ Z : Type u} [CommGroup S] [CommGroup S₁] [Group Z]
    [TopologicalSpace S] [TopologicalSpace S₁] (P : GroupExtension Z S₁ S) (lam : Z →* ℂˣ)
    (tr tx : TwoCocycle ρ) (u' : W → AnalyticDual τ)
    (J : ordinaryCocycles τ q →* (S₁ →ₜ* ℂˣ)), TorusComparisonAt f q P lam tx u' J →
    ∀ (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hP : Continuous P.rightHom),
      let d : S₁ →ₜ* S := ⟨P.rightHom, hP⟩
      ∀ (hL : IsOrdinaryTorusLLC ρ q L) (hJ : IsOrdinaryTorusLLC τ q J)
        (hn : IsNaturalTorusLLC f q L J d) (hd : BoundedCochainLifting ρ q)
        (hd₁ : BoundedCochainLifting τ q), TorusCoverAt ρ q L hL hd →
      ∀ (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity 2 ℂ),
        Represents ρ x tr → Represents ρ y tx →
        let U := universalTorusExtension ρ q L hL hd
        let U₁ := universalTorusExtension τ q J hJ hd₁
        let R := torusExtension ρ q L hL hd x
        let X := torusExtension ρ q L hL hd y
        let X₁ := pullbackExtension X P.rightHom
        let i := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
        let g := toFinitePushout U (universalTorusCentral ρ q L hL hd) y
        let h := pullbackLift R.rightHom X.rightHom i g rfl
        let π := universalTorusMap f q L J d hL hJ hn
        let g₁ := pullbackLift X.rightHom P.rightHom (g.comp π.toMonoidHom) U₁.rightHom rfl
        ∀ (u₀ : ParameterCochain tx q),
        ∃ (u₁ : ParameterCochain (adjointCocycle f tx) q) (b : ordinaryCocycles τ q),
          (∀ w, u₁.val w = u' w) ∧ (∀ w, b.val w = u' w / analyticPull f (u₀.val w)) ∧
          (∃! μ, HasFiniteParameter X g u₀ μ) ∧ (∃! μ₁, HasFiniteParameter X₁ g₁ u₁ μ₁) ∧
          ∀ (r : ParameterCochain tr q) (k : ParameterCochain (tr / tx) q)
            (a : ordinaryCocycles ρ q),
            (∃ c : AnalyticDual ρ, ∀ w, k.val w * u₀.val w / r.val w =
              c * a.val w * (q w • c⁻¹)) →
            (∃! χ, HasFiniteParameter R i r χ) ∧ (∃! I, HasRelativeParameter R X h k I) ∧
            ∀ {V : Type u} [Group V] (E : GroupExtension (rootsOfUnity 2 ℂ) V S)
              (e : FinitePushout U (universalTorusCentral ρ q L hL hd) x ≃* V),
              (∀ z, e (R.inl z) = E.inl z) → (∀ l, E.rightHom (e l) = R.rightHom l) →
              ∀ (t : S) (pin : V → ℂ) (θ : V →* ℂˣ) (Δ : ℂ),
              PrimeFibreLaw E t pin θ (L a).toMonoidHom Δ →
              ∀ χ I μ μ₁, HasFiniteParameter R i r χ → χ.val.toMonoidHom = θ.comp e.toMonoidHom →
                HasRelativeParameter R X h k I → HasFiniteParameter X g u₀ μ →
                HasFiniteParameter X₁ g₁ u₁ μ₁ →
                ComparedFibre R X P t (pin ∘ e) Δ lam I.toMonoidHom μ.val.toMonoidHom
                  μ₁.val.toMonoidHom (J b).toMonoidHom

end Langlands.Endoscopy.Cover
