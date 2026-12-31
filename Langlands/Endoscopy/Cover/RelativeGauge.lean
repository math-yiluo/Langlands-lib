import Langlands.Endoscopy.Cover.TorusTransport
import Langlands.Endoscopy.Cover.RelativeSections
import Langlands.Endoscopy.Cover.GaugeLimit

/-! # The relative character over a system of gauges -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v w z r

/-- After torus conjugacy the two new sections differ from the old ones
by `sG` and `sH`. Only their ratio must be finite of exponent dividing `n`. -/
def IsRelativeGaugeChange {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {ρ : Representation ℤ Γ M} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {B : Type w} [Group B] [TopologicalSpace B] (j : AnalyticDual ρ →* B)
    {tG tH tG' tH' : TwoCocycle ρ}
    (g : weilPullback tG q →ₜ* B) (h : weilPullback tH q →ₜ* B)
    (g' : weilPullback tG' q →ₜ* B) (h' : weilPullback tH' q →ₜ* B)
    (n : ℕ) (s : W → AnalyticDual ρ) : Prop :=
  (Set.range s).Finite ∧ (∀ w, s w ^ n = 1) ∧
  ∃ (a b : AnalyticDual ρ) (sG sH : W → AnalyticDual ρ), ∀ w,
    s w = sG w / sH w ∧
    j a * g' (weilPoint tG' q 1 w) * (j a)⁻¹ = j (sG w) * g (weilPoint tG q 1 w) ∧
    j b * h' (weilPoint tH' q 1 w) * (j b)⁻¹ = j (sH w) * h (weilPoint tH q 1 w)

/-- A coherent system of isomorphisms uniquely specified by the projection and
character, with the character on compatible tuples computed in any coordinate. -/
def IsCharacterLimit {I : Type r} {A : I → Type u} [∀ i, Group (A i)]
    [∀ i, TopologicalSpace (A i)] {S : Type z} [Group S] {n : ℕ}
    (X : ∀ i, GroupExtension (rootsOfUnity n ℂ) (A i) S)
    (χ : ∀ i, GenuineCharacter (X i).inl) (f : ∀ i k, A i ≃ₜ* A k) : Prop :=
  (∀ i k, (∀ p, (X k).rightHom (f i k p) = (X i).rightHom p) ∧
    (∀ p, (χ k).val (f i k p) = (χ i).val p) ∧
    ∀ e : A i → A k, (∀ p, (X k).rightHom (e p) = (X i).rightHom p) →
      (∀ p, (χ k).val (e p) = (χ i).val p) → e = f i k) ∧
  (∀ i p, f i i p = p) ∧ (∀ i k l p, f k l (f i k p) = f i l p) ∧
  (∀ i, ∃ e : ↥(gaugeLimit f) ≃ₜ* A i, ∀ p, e p = p.val i) ∧
  ∃! η : ↥(gaugeLimit f) →ₜ* ℂˣ, ∀ i p, η p = (χ i).val (p.val i)

/-- Gauge independence in Construction 3.3.1, given the parameters of the
relative characters for all torus conjugates in each gauge. -/
def RelativeGaugeStatement : Prop :=
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    (ρ : Representation ℤ Γ M) {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
    {B : Type w} [Group B] [TopologicalSpace B] (j : AnalyticDual ρ →* B), Function.Injective j →
    ∀ {S : Type z} [CommGroup S] [TopologicalSpace S]
      (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
      (hd : BoundedCochainLifting ρ q), TorusCoverAt ρ q L hL hd →
    ∀ {I : Type r} [Nonempty I] (n : ℕ) [NeZero n]
      (x : I → PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
      (t tG tH : I → TwoCocycle ρ), (∀ i, Represents ρ (x i) (t i)) →
    ∀ (g : ∀ i, weilPullback (tG i) q →ₜ* B) (h : ∀ i, weilPullback (tH i) q →ₜ* B),
      (∀ i k, ∃ s, IsRelativeGaugeChange j (g i) (h i) (g k) (h k) n s) →
      let U := universalTorusExtension ρ q L hL hd
      let c := universalTorusCentral ρ q L hL hd
      let X := fun i => torusExtension ρ q L hL hd (x i)
      ∀ χ : ∀ i, GenuineCharacter (X i).inl,
        (∀ i a b, ∃ k : ParameterCochain (t i) q, HasSectionRatio j (g i) (h i) a b k ∧
          HasFiniteParameter (X i) (toFinitePushout U c (x i)) k (χ i)) →
        ∃! f, IsCharacterLimit X χ f ∧
          ∀ i k s, IsRelativeGaugeChange j (g i) (h i) (g k) (h k) n s →
            ∃ d : BoundedPairs ρ q, negativeDifferential ρ q d = t i / t k ∧ d ^ n = 1 ∧
              (∀ w, (BoundedPairs.rep ρ q d).val.2 w = s w) ∧
              IsTorusTransport hL hd (x i) (x k) d (f i k)

end Langlands.Endoscopy.Cover
