import Langlands.Endoscopy.Cover.RelativeSections
import Langlands.Endoscopy.Cover.ZPairTorus

/-! # The third factor in the auxiliary L-group and the relative character -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u

section
variable {Γ M N W : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  [Group W] [TopologicalSpace W] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  {q : W →ₜ* Γ} {A B C : Type u} [Group A] [Group B] [TopologicalSpace B] [Group C]

/-- Compare the images of the two χ-twisted sections in the auxiliary group.
The lift through `i` places the ambient embedding in the domain of `ξ`. -/
def IsAuxiliaryRatio (f : Representation.IntertwiningMap τ ρ)
    (i : A →* B) (ξ : A →* C) (j₁ : AnalyticDual τ →* C)
    {tG : TwoCocycle ρ} (g : weilPullback tG q →ₜ* B) (h₀ : W → C)
    (rG rH : W → AnalyticDual ρ) (a : W → AnalyticDual τ) : Prop :=
  ∀ w, ∃ y : A, i y = g (weilPoint tG q (rG w) w) ∧
    j₁ (analyticPull f (rH w)) * h₀ w = j₁ (a w) * ξ y

end

/-- Recover the third-factor cocycle by comparison in the auxiliary group.
The relative character is computed from the original untwisted sections. -/
def PositionComparisonStatement : Prop :=
  RelativeSectionsStatement.{u,u,u,u} → RelativeCharacterStatement.{u,u,u} →
  WeilEvaluationStatement.{u,u,u} →
  ∀ {Γ M N W : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    [Group W] [TopologicalSpace W] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : Representation.IntertwiningMap τ ρ) (q : W →ₜ* Γ)
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (p : B →* W) (j : AnalyticDual ρ →* B), Topology.IsEmbedding j →
    (∀ y, p y = 1 → (∀ x, y * j x = j x * y) → y ∈ j.range) →
    ∀ (tG tH tr tx : TwoCocycle ρ), tr / tx = tG / tH →
    ∀ (g : weilPullback tG q →ₜ* B) (h : weilPullback tH q →ₜ* B),
    IsTorusLMap p j g → IsTorusLMap p j h →
    ∀ {S S₁ Z : Type u} [CommGroup S] [CommGroup S₁] [Group Z]
      [TopologicalSpace S] [TopologicalSpace S₁] (P : GroupExtension Z S₁ S) (lam : Z →* ℂˣ)
      (u₀ : W → AnalyticDual τ) (J : ordinaryCocycles τ q →* (S₁ →ₜ* ℂˣ)),
    TorusComparisonAt f q P lam tx u₀ J →
    ∀ (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hP : Continuous P.rightHom),
      let d : S₁ →ₜ* S := ⟨P.rightHom, hP⟩
      ∀ (hL : IsOrdinaryTorusLLC ρ q L) (hJ : IsOrdinaryTorusLLC τ q J)
        (hn : IsNaturalTorusLLC f q L J d) (hd : BoundedCochainLifting ρ q)
        (hd₁ : BoundedCochainLifting τ q), TorusCoverAt ρ q L hL hd →
      ∀ (n : ℕ) [NeZero n] (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ),
        Represents ρ x tr → Represents ρ y tx →
        let U := universalTorusExtension ρ q L hL hd
        let U₁ := universalTorusExtension τ q J hJ hd₁
        let R := torusExtension ρ q L hL hd x
        let X := torusExtension ρ q L hL hd y
        let X₁ := pullbackExtension X P.rightHom
        let v := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
        let w₀ := toFinitePushout U (universalTorusCentral ρ q L hL hd) y
        let b := pullbackLift R.rightHom X.rightHom v w₀ rfl
        let π := universalTorusMap f q L J d hL hJ hn
        let v₁ := pullbackLift X.rightHom P.rightHom (w₀.comp π.toMonoidHom) U₁.rightHom rfl
        let position := fun I => ∀ a b' (k : ParameterCochain (tr / tx) q),
          HasSectionRatio j g h a b' k → HasRelativeParameter R X b k I
        ∃ u₁ : ParameterCochain (adjointCocycle f tx) q, (∀ w, u₁.val w = u₀ w) ∧
          (∃! μ, HasFiniteParameter X₁ v₁ u₁ μ) ∧ (∃! I, position I) ∧
        ∀ {A C : Type u} [Group A] [Group C] (i : A →* B) (ξ : A →* C)
          (jA : AnalyticDual ρ →* A) (j₁ : AnalyticDual τ →* C) (h₀ : W → C),
          Function.Injective i → Function.Injective j₁ →
          (∀ z, i (jA z) = j z) → (∀ z, ξ (jA z) = j₁ (analyticPull f z)) →
          (∀ w, ∃ y : A, i y = h (weilPoint tH q 1 w) ∧ ξ y = j₁ (u₀ w)⁻¹ * h₀ w) →
          ∀ (rG rH : W → AnalyticDual ρ) (r : ParameterCochain tr q),
          (∀ w, r.val w = rG w / rH w) →
          ∃ a : ordinaryCocycles τ q,
            (∀ c, IsAuxiliaryRatio f i ξ j₁ g h₀ rG rH c ↔ c = ⇑a.val) ∧
            (∀ z, J a (P.inl z) = (lam z)⁻¹) ∧
            (∃! χ, HasFiniteParameter R v r χ) ∧
            ∀ χ I μ, HasFiniteParameter R v r χ → position I → HasFiniteParameter X₁ v₁ u₁ μ →
              IsToralComparison R X P (rootsOfUnity n ℂ).subtype lam I.toMonoidHom
                χ.val.toMonoidHom (J a).toMonoidHom μ.val.toMonoidHom

end Langlands.Endoscopy.Cover
