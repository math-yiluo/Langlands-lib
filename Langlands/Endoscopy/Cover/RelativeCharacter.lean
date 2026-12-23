import Langlands.Endoscopy.Cover.WeilEvaluation
import Langlands.Endoscopy.Cover.Descent

/-! # The relative character on the two torus covers in the comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v w y z

section
variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W] {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ}
  {S : Type w} [CommGroup S] [TopologicalSpace S]
  {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} {hL : IsOrdinaryTorusLLC ρ q L}
  {E : Type y} [Group E] [TopologicalSpace E] {D : Type z} [Group D] [TopologicalSpace D]
  {n : ℕ} (R : GroupExtension (rootsOfUnity n ℂ) E S)
  (X : GroupExtension (rootsOfUnity n ℂ) D S)

/-- The graph of a genuine character after pullback to the pseudo-universal cover. -/
def HasFiniteParameter (f : UniversalTorusCover ρ q L hL →* E)
    {t : TwoCocycle ρ} (c : ParameterCochain t q) (θ : GenuineCharacter R.inl) : Prop :=
  ∀ p, HasWeilValue p t (fun w => AnalyticDual.character ρ (c.val w)) (θ.val (f p))

/-- A character on the pullback with opposite kernel actions, evaluated on the
image of the pseudo-universal cover. This definition only uses its own parameter. -/
def HasRelativeParameter (f : UniversalTorusCover ρ q L hL →* Pullback R.rightHom X.rightHom)
    {t : TwoCocycle ρ} (k : ParameterCochain t q)
    (I : Pullback R.rightHom X.rightHom →ₜ* ℂˣ) : Prop :=
  IsComparingCharacter R X (rootsOfUnity n ℂ).subtype (rootsOfUnity n ℂ).subtype I.toMonoidHom ∧
  ∀ p, HasWeilValue p t (fun w => AnalyticDual.character ρ (k.val w)) (I (f p))

end

/-- The relative parameter determines the character without choosing the two
individual parameters. Their choice gives the ordinary cocycle of the comparison.
The base `S` may be the auxiliary torus, with both covers pulled back to it. -/
def RelativeCharacterStatement : Prop :=
  WeilEvaluationStatement.{u,v,w} →
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {W : Type v} [Group W] [TopologicalSpace W]
    (ρ : Representation ℤ Γ M) (q : W →ₜ* Γ)
    {S : Type w} [CommGroup S] [TopologicalSpace S]
    (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q), TorusCoverAt ρ q L hL hd →
  ∀ (n : ℕ) [NeZero n] (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
    (tr tx : TwoCocycle ρ), Represents ρ x tr → Represents ρ y tx →
    let U := universalTorusExtension ρ q L hL hd
    let R := torusExtension ρ q L hL hd x
    let X := torusExtension ρ q L hL hd y
    let f := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
    let g := toFinitePushout U (universalTorusCentral ρ q L hL hd) y
    let h := pullbackLift R.rightHom X.rightHom f g rfl
    (∀ r : ParameterCochain tr q, ∃! χ, HasFiniteParameter R f r χ) ∧
    (∀ u₁ : ParameterCochain tx q, ∃! μ, HasFiniteParameter X g u₁ μ) ∧
    (∀ k : ParameterCochain (tr / tx) q, ∃! I, HasRelativeParameter R X h k I) ∧
    ∀ (r : ParameterCochain tr q) (u₁ : ParameterCochain tx q) (k : ParameterCochain (tr / tx) q),
      ∃ z : ordinaryCocycles ρ q,
        (∀ w, z.val w = k.val w * u₁.val w / r.val w) ∧
        ∀ χ μ I, HasFiniteParameter R f r χ → HasFiniteParameter X g u₁ μ →
          HasRelativeParameter R X h k I →
          ∀ p : Pullback R.rightHom X.rightHom,
            χ.val p.val.1 * L z (R.rightHom p.val.1) = I p * μ.val p.val.2

end Langlands.Endoscopy.Cover
