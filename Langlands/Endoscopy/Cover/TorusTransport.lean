import Langlands.Endoscopy.Cover.RelativeCharacter

/-! # Transport of genuine torus characters by a bounded cochain -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v z

/-- On the universal lift the correction is evaluation at the bounded pair.
The direction is from the cover for `x` to the one for `y`. -/
def IsTorusTransport {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {ρ : Representation ℤ Γ M} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {S : Type z} [CommGroup S] [TopologicalSpace S]
    {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q) {n : ℕ}
    (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ) (b : BoundedPairs ρ q)
    (e : FinitePushout (universalTorusExtension ρ q L hL hd) (universalTorusCentral ρ q L hL hd) x ≃ₜ*
      FinitePushout (universalTorusExtension ρ q L hL hd) (universalTorusCentral ρ q L hL hd) y) : Prop :=
  let U := universalTorusExtension ρ q L hL hd
  let c := universalTorusCentral ρ q L hL hd
  let X := torusExtension ρ q L hL hd x
  let Y := torusExtension ρ q L hL hd y
  (∀ a, e (X.inl a) = Y.inl a) ∧ (∀ p, Y.rightHom (e p) = X.rightHom p) ∧
    ∀ u : UniversalTorusCover ρ q L hL, ∃ ε : rootsOfUnity n ℂ,
      (ε : ℂˣ) = Circle.toUnits (u.val.2 b) ∧
      e (toFinitePushout U c x u) = Y.inl ε * toFinitePushout U c y u

/-- A bounded pair of exponent dividing the common degree transports the
finite cover and all genuine characters with the indicated parameters. -/
def TorusTransportStatement : Prop :=
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    (ρ : Representation ℤ Γ M) {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
    {S : Type z} [CommGroup S] [TopologicalSpace S]
    (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q), TorusCoverAt ρ q L hL hd →
  ∀ (n : ℕ) [NeZero n] (x y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
    (t s : TwoCocycle ρ), Represents ρ x t → Represents ρ y s →
    ∀ b : BoundedPairs ρ q, negativeDifferential ρ q b = t / s → b ^ n = 1 →
    let U := universalTorusExtension ρ q L hL hd
    let c := universalTorusCentral ρ q L hL hd
    let X := torusExtension ρ q L hL hd x
    let Y := torusExtension ρ q L hL hd y
    (∃! e, IsTorusTransport hL hd x y b e) ∧
    ∀ e, IsTorusTransport hL hd x y b e →
    ∀ (k : ParameterCochain t q) (k' : ParameterCochain s q),
      (∀ w, k.val w = (BoundedPairs.rep ρ q b).val.2 w * k'.val w) →
      ∀ χ ψ, HasFiniteParameter X (toFinitePushout U c x) k χ →
        HasFiniteParameter Y (toFinitePushout U c y) k' ψ →
        (∀ p, ψ.val (e p) = χ.val p) ∧
        ∀ f : FinitePushout U c x → FinitePushout U c y,
          (∀ p, Y.rightHom (f p) = X.rightHom p) → (∀ p, ψ.val (f p) = χ.val p) → f = e

end Langlands.Endoscopy.Cover
