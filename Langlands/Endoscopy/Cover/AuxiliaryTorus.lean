import Langlands.Endoscopy.Cover.TorusFunctor
import Langlands.Endoscopy.Cover.RelativeCharacter

/-! # Comparison after passage to the auxiliary torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v w s

/-- In the notation of (4.5.1), the root and relative parameters `r` and `k`
live over the original torus. Only `u₁`, the parameter of the comparing
character, needs the enlarged dual torus. -/
def AuxiliaryTorusStatement : Prop :=
  TorusFunctorStatement.{u,v,w,s} → RelativeCharacterStatement.{u,v,w} →
  WeilEvaluationStatement.{u,v,w} → WeilEvaluationStatement.{u,v,s} →
  ∀ {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} (f : Representation.IntertwiningMap τ ρ)
    {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
    {S : Type w} {S₁ : Type s} [CommGroup S] [CommGroup S₁]
    [TopologicalSpace S] [TopologicalSpace S₁]
    (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (J : ordinaryCocycles τ q →* (S₁ →ₜ* ℂˣ))
    (d : S₁ →ₜ* S) (hL : IsOrdinaryTorusLLC ρ q L) (hJ : IsOrdinaryTorusLLC τ q J)
    (hn : IsNaturalTorusLLC f q L J d) (hd : BoundedCochainLifting ρ q)
    (hd₁ : BoundedCochainLifting τ q), TorusCoverAt ρ q L hL hd →
    let π := universalTorusMap f q L J d hL hJ hn
    (∀ t (c : ParameterCochain t q) (p : UniversalTorusCover τ q J hJ) (a : ℂˣ),
      HasWeilValue (π p) t (fun w => AnalyticDual.character ρ (c.val w)) a →
      HasWeilValue p (adjointCocycle f t)
        (fun w => AnalyticDual.character τ (analyticPull f (c.val w))) a) ∧
    ∀ (n : ℕ) [NeZero n] (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
      (tr tx : TwoCocycle ρ), Represents ρ x tr → Represents ρ y tx →
      let U := universalTorusExtension ρ q L hL hd
      let U₁ := universalTorusExtension τ q J hJ hd₁
      let R := torusExtension ρ q L hL hd x
      let X := torusExtension ρ q L hL hd y
      let X₁ := pullbackExtension X d.toMonoidHom
      let i := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
      let g := toFinitePushout U (universalTorusCentral ρ q L hL hd) y
      let h := pullbackLift R.rightHom X.rightHom i g rfl
      let g₁ := pullbackLift X.rightHom d.toMonoidHom (g.comp π.toMonoidHom) U₁.rightHom rfl
      ∀ u₁ : ParameterCochain (adjointCocycle f tx) q,
        (∃! μ, HasFiniteParameter X₁ g₁ u₁ μ) ∧
        ∀ (r : ParameterCochain tr q) (k : ParameterCochain (tr / tx) q),
        ∃ z : ordinaryCocycles τ q,
          (∀ w, z.val w = analyticPull f (k.val w) * u₁.val w / analyticPull f (r.val w)) ∧
          ∀ μ, HasFiniteParameter X₁ g₁ u₁ μ →
            (∀ b : d.toMonoidHom.ker,
              μ.val (pullbackKerLift X.rightHom d.toMonoidHom b) = J z b.val) ∧
            ∀ χ I, HasFiniteParameter R i r χ → HasRelativeParameter R X h k I →
            ∀ (p : Pullback R.rightHom X.rightHom) (a : Pullback X.rightHom d.toMonoidHom),
              p.val.2 = a.val.1 → χ.val p.val.1 * J z a.val.2 = I p * μ.val a

end Langlands.Endoscopy.Cover
