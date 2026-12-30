import Langlands.Endoscopy.Cover.BaerDifference
import Langlands.Endoscopy.Cover.RelativeSections

/-! # Relative position on the four torus covers -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r z

/-- The canonical difference map in the finite torus model. It descends
from the fiber product and preserves the simultaneous universal lift. -/
def IsTorusDifference {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {ρ : Representation ℤ Γ M} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {S : Type z} [CommGroup S] [TopologicalSpace S]
    {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} {hL : IsOrdinaryTorusLLC ρ q L}
    (hd : BoundedCochainLifting ρ q) {n : ℕ}
    (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
    (π : Pullback (torusExtension ρ q L hL hd x).rightHom (torusExtension ρ q L hL hd y).rightHom
      →ₜ* FinitePushout (universalTorusExtension ρ q L hL hd) (universalTorusCentral ρ q L hL hd)
        (x / y)) : Prop :=
  let U := universalTorusExtension ρ q L hL hd
  let c := universalTorusCentral ρ q L hL hd
  let X := torusExtension ρ q L hL hd x
  let Y := torusExtension ρ q L hL hd y
  let Z := torusExtension ρ q L hL hd (x / y)
  let d := pullbackLift X.rightHom Y.rightHom (toFinitePushout U c x) (toFinitePushout U c y) rfl
  IsBaerDifference X Y Z π ∧ ∀ a, π (d a) = toFinitePushout U c (x / y) a

/-- A single genuine character on the last quotient, together with its
pullback as the relative character, for a family of parameters. -/
def HasQuotientCharacter {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {ρ : Representation ℤ Γ M} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {S : Type z} [CommGroup S] [TopologicalSpace S]
    {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q) {n : ℕ}
    (r x : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
    {t : TwoCocycle ρ} (P : ParameterCochain t q → Prop) : Prop :=
  let U := universalTorusExtension ρ q L hL hd
  let c := universalTorusCentral ρ q L hL hd
  let R := torusExtension ρ q L hL hd r
  let X := torusExtension ρ q L hL hd x
  let Z := torusExtension ρ q L hL hd (r / x)
  let d := pullbackLift R.rightHom X.rightHom (toFinitePushout U c r)
    (toFinitePushout U c x) rfl
  IsCoveringMap Z.rightHom ∧ (∃! π, IsTorusDifference (hL := hL) hd r x π) ∧
  ∃! η : GenuineCharacter Z.inl, ∀ k, P k →
    HasFiniteParameter Z (toFinitePushout U c (r / x)) k η ∧
    ∀ π, IsTorusDifference (hL := hL) hd r x π → HasRelativeParameter R X d k (η.val.comp π)

/-- Construction 3.3.1 at a common degree and gauge. The two torus maps
are compared after composing the second with the subgroup embedding.
The character on the final quotient works for all torus conjugates. -/
def FourCoversStatement : Prop :=
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    (ρ : Representation ℤ Γ M) {W : Type v} [Group W] [TopologicalSpace W]
    (q : W →ₜ* Γ) {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type r} [Group H] [TopologicalSpace H]
    (pG : G →* W) (pH : H →* W) (jG : AnalyticDual ρ →* G) (jH : AnalyticDual ρ →* H)
    (l : H →ₜ* G), (∀ y, pG (l y) = pH y) → (∀ x, l (jH x) = jG x) →
    Topology.IsEmbedding jG →
    (∀ y, pG y = 1 → (∀ x, y * jG x = jG x * y) → y ∈ jG.range) →
    ∀ (tG tH aG aH : TwoCocycle ρ)
      (g : weilPullback (aG * tG) q →ₜ* G) (h : weilPullback (aH * tH) q →ₜ* H),
      IsTorusLMap pG jG g → IsTorusLMap pH jH h →
      let f := l.comp h
      let t := (tG / tH) / (aH / aG)
      (∃! e : weilPullback (aH * tH) q ≃ₜ* weilPullback (aG * tG) q, ∀ y, f y = g (e y)) ∧
      (∀ a b, ∃! k : ParameterCochain t q, HasSectionRatio jG g f a b k) ∧
      ∀ k : ParameterCochain t q, HasSectionRatio jG g f 1 1 k →
        (∃ e : weilPullback (aH * tH) q ≃ₜ* weilPullback (aG * tG) q, (∀ y, f y = g (e y)) ∧
          ∀ x w, e (weilPoint (aH * tH) q x w) = weilPoint (aG * tG) q (x * k.val w) w) ∧
        ∀ {S : Type z} [CommGroup S] [TopologicalSpace S]
          (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
          (hd : BoundedCochainLifting ρ q), TorusCoverAt ρ q L hL hd →
        ∀ (n : ℕ) [NeZero n]
          (rG rH xG xH : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ),
          Represents ρ rG tG → Represents ρ rH tH → Represents ρ xG aG → Represents ρ xH aH →
          let r := rG / rH
          let x := xH / xG
          Represents ρ (r / x) t ∧
          (∃! π, IsTorusDifference (hL := hL) hd rG rH π) ∧
          (∃! π, IsTorusDifference (hL := hL) hd xH xG π) ∧
          HasQuotientCharacter hL hd r x (t := t) (fun k' => ∃ a b, HasSectionRatio jG g f a b k')

end Langlands.Endoscopy.Cover
