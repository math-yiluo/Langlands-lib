import Langlands.Endoscopy.Cover.RootFactor
import Langlands.Endoscopy.Cover.BaerDifference

/-! # The prime factor for two covered groups on their common torus -/

noncomputable section
namespace Langlands.Endoscopy.Cover
open GroupTheory

universe u v w z

section
variable {S : Type u} [Group S] {V : Type v} [Group V]
  {D E : Type w} [Group D] [Group E] {A : Type z} [Group A] {n : ℕ}
  (R : GroupExtension (rootsOfUnity 2 ℂ) V S)
  (H : GroupExtension (rootsOfUnity n ℂ) D S) (G : GroupExtension (rootsOfUnity n ℂ) E S)
  (X : GroupExtension (rootsOfUnity n ℂ) A S)

/-- Simultaneous kernel translation of the two covered elements. -/
def shiftPair (a b : rootsOfUnity n ℂ) (p : Pullback H.rightHom G.rightHom) :
    Pullback H.rightHom G.rightHom :=
  ⟨(H.inl a * p.val.1, G.inl b * p.val.2), by
    change H.rightHom (_ * _) = G.rightHom (_ * _)
    simpa using (show H.rightHom p.val.1 = G.rightHom p.val.2 from p.property)⟩

/-- Equation (4.4.1) in common torus coordinates. The quotient `π` takes
`H` minus `G` and the intervening `primeOnTorus` uses its Baer inverse. -/
def pairedPrime (π : Pullback H.rightHom G.rightHom →* A) (pin : V → ℂ)
    (I : Pullback R.rightHom X.rightHom →* ℂˣ) (ε : ℂ)
    (p : Pullback H.rightHom G.rightHom) : ℂ := primeOnTorus R X pin I ε (π p)

/-- Independence of the root lift, the two central transformation laws, and
variation of the pinning term measured at a single lift. -/
def IsPairedPrime (π : Pullback H.rightHom G.rightHom →* A) (pin : V → ℂ)
    (I : Pullback R.rightHom X.rightHom →* ℂˣ) : Prop :=
  let Δ := pairedPrime R H G X π pin I
  IsComparingCharacter R X (rootsOfUnity 2 ℂ).subtype (rootsOfUnity n ℂ).subtype I ∧
  (∀ ε, IsPrimeOnTorus R X pin I (rootsOfUnity n ℂ).subtype ε) ∧
  ∀ ε p, (∀ a b, Δ ε (shiftPair H G a b p) = ((b : ℂˣ) : ℂ) * ((a : ℂˣ) : ℂ)⁻¹ * Δ ε p) ∧
    ∀ r, R.rightHom r = H.rightHom p.val.1 →
      ∃ hr : R.rightHom r = X.rightHom (π p),
        Δ ε p = ε * (pin r)⁻¹ * (I ⟨(r,π p),hr⟩ : ℂ) ∧
        (Δ ε p = 0 ↔ ε = 0 ∨ pin r = 0) ∧
        ∀ pin' ∈ genuineSpace R (rootsOfUnity 2 ℂ).subtype, pin r ≠ 0 →
          pairedPrime R H G X π pin' I ε p = pin r * (pin' r)⁻¹ * Δ ε p
end

/-- Restrict the relative character to the original root double cover,
keeping both group covers at the common degree. -/
def rootRestriction {S : Type u} [Group S] {V : Type v} [Group V]
    {A B : Type z} [Group A] [Group B] {n : ℕ}
    (R : GroupExtension (rootsOfUnity 2 ℂ) V S)
    (T : GroupExtension (rootsOfUnity n ℂ) B S) (X : GroupExtension (rootsOfUnity n ℂ) A S)
    (i : V →* B) (hi : ∀ r, T.rightHom (i r) = R.rightHom r)
    (ν : Pullback T.rightHom X.rightHom →* ℂˣ) : Pullback R.rightHom X.rightHom →* ℂˣ :=
  ν.comp (pullbackLift T.rightHom X.rightHom (i.comp (pullbackFst R.rightHom X.rightHom))
    (pullbackSnd R.rightHom X.rightHom) (MonoidHom.ext fun p => (hi p.val.1).trans p.property))

/-- The common-degree Baer differences give the prime factor on the two
cover variables for any genuine pinning term and either normalization. -/
def PairedPrimeStatement : Prop :=
  ∀ {S : Type u} [Group S] {V : Type v} [Group V]
    {D E : Type w} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
    {A B C : Type z} [Group A] [Group B] [Group C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] {n : ℕ} [NeZero n]
    (R : GroupExtension (rootsOfUnity 2 ℂ) V S)
    (H : GroupExtension (rootsOfUnity n ℂ) D S) (G : GroupExtension (rootsOfUnity n ℂ) E S)
    (X : GroupExtension (rootsOfUnity n ℂ) A S) (T : GroupExtension (rootsOfUnity n ℂ) B S)
    (Z : GroupExtension (rootsOfUnity n ℂ) C S)
    (π : Pullback H.rightHom G.rightHom →ₜ* A) (σ : Pullback T.rightHom X.rightHom →ₜ* C),
    IsBaerDifference H G X π → IsBaerDifference T X Z σ →
    ∀ (i : V →* B) (hi : ∀ r, T.rightHom (i r) = R.rightHom r),
      (∀ a, ∃ b, i (R.inl a) = T.inl b ∧ (b : ℂˣ) = (a : ℂˣ)) →
      ∀ (η : GenuineCharacter Z.inl) (pin : V → ℂ), pin ∈ genuineSpace R (rootsOfUnity 2 ℂ).subtype →
        let I := rootRestriction R T X i hi (η.val.comp σ).toMonoidHom
        IsPairedPrime R H G X π.toMonoidHom pin I

end Langlands.Endoscopy.Cover
