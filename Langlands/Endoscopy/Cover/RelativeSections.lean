import Langlands.Endoscopy.Cover.CanonicalEmbedding
import Langlands.Endoscopy.Cover.RelativeCharacter

/-! # Relative position of two L-embeddings of covered tori -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u v w z

section
variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {ρ : Representation ℤ Γ M} {W : Type v} [Group W] [TopologicalSpace W]
  {q : W →ₜ* Γ} {B : Type w} [Group B] [TopologicalSpace B]

/-- A homomorphism over the Weil group restricting to the given dual torus map. -/
def IsTorusLMap (p : B →* W) (j : AnalyticDual ρ →* B)
    {t : TwoCocycle ρ} (f : weilPullback t q →ₜ* B) : Prop :=
  (∀ z, f (weilPoint t q z 1) = j z) ∧ ∀ y, p (f y) = y.val.2

/-- The relative parameter of the two images after conjugating the first by
`j a` and the second by `j b`. The second section is written on the left. -/
def HasSectionRatio (j : AnalyticDual ρ →* B) {tG tH : TwoCocycle ρ}
    (g : weilPullback tG q →ₜ* B) (h : weilPullback tH q →ₜ* B)
    (a b : AnalyticDual ρ) {t : TwoCocycle ρ} (k : ParameterCochain t q) : Prop :=
  ∀ w, j b * h (weilPoint tH q 1 w) * (j b)⁻¹ =
    j (k.val w) * (j a * g (weilPoint tG q 1 w) * (j a)⁻¹)

end

/-- Construction 3.3.1 after identifying the two dual tori. The opposite
kernel actions on the fibre product realize the Baer difference. -/
def RelativeSectionsStatement : Prop :=
  RelativeCharacterStatement.{u,v,z} → WeilEvaluationStatement.{u,v,z} →
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    (ρ : Representation ℤ Γ M) {W : Type v} [Group W] [TopologicalSpace W]
    (q : W →ₜ* Γ) {B : Type w} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (p : B →* W) (j : AnalyticDual ρ →* B), Topology.IsEmbedding j →
    (∀ y, p y = 1 → (∀ x, y * j x = j x * y) → y ∈ j.range) →
    ∀ (tG tH tr tx : TwoCocycle ρ), tr / tx = tG / tH →
    ∀ (g : weilPullback tG q →ₜ* B) (h : weilPullback tH q →ₜ* B),
    IsTorusLMap p j g → IsTorusLMap p j h →
    (∃! e : weilPullback tH q ≃ₜ* weilPullback tG q, ∀ y, h y = g (e y)) ∧
    (∀ a b, ∃! k : ParameterCochain (tr / tx) q, HasSectionRatio j g h a b k) ∧
    (∀ k : ParameterCochain (tr / tx) q, HasSectionRatio j g h 1 1 k →
      (∃ e : weilPullback tH q ≃ₜ* weilPullback tG q, (∀ y, h y = g (e y)) ∧
        ∀ x w, e (weilPoint tH q x w) = weilPoint tG q (x * k.val w) w) ∧
      (∀ a b k', HasSectionRatio j g h a b (t := tr / tx) k' →
        ∀ w, k'.val w = b / a * k.val w * (q w • (b / a)⁻¹)) ∧
      ∀ {S : Type z} [CommGroup S] [TopologicalSpace S]
        (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
        (hd : BoundedCochainLifting ρ q), TorusCoverAt ρ q L hL hd →
      ∀ (n : ℕ) [NeZero n] (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ),
        Represents ρ x tr → Represents ρ y tx →
        let U := universalTorusExtension ρ q L hL hd
        let R := torusExtension ρ q L hL hd x
        let X := torusExtension ρ q L hL hd y
        let f := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
        let i := toFinitePushout U (universalTorusCentral ρ q L hL hd) y
        let d := pullbackLift R.rightHom X.rightHom f i rfl
        ∃! I, ∀ a b (k' : ParameterCochain (tr / tx) q), HasSectionRatio j g h a b k' →
          HasRelativeParameter R X d k' I)

end Langlands.Endoscopy.Cover
