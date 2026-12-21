import Langlands.Endoscopy.Rigid.Isocrystal

/-! # Statements: basic isocrystals and rigid inner twists
(Kaletha, *Rigid inner forms vs isocrystals*, §3.1, §3.3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

/-- Kottwitz's distinguished extension exists: for a `p`-adic field `F` there is an extension of
`Γ` by `𝔻` whose class is the distinguished element of `H²(Γ, 𝔻)` ("vs isocrystals" §3.1,
display (3.1)). -/
def DistinguishedExtensionExistenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K],
    ∃ E : DExtension F K, E.IsDistinguished (Local.invariant F K)

/-- "vs isocrystals" §3.3: the distinguished extension is the push-out of Kaletha's canonical
extension `W` along `φ : u → 𝔻`; for a canonical `W` and a distinguished `𝓔` there is a
continuous homomorphism `W → 𝓔` restricting to `φ` on `u` and lying over `Γ` (diagram (3.13)). -/
def PushoutRealizationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] (W : UExtension F K),
    W.IsCanonical (Local.invariant F K) → ∀ E : DExtension F K,
      E.IsDistinguished (Local.invariant F K) → ∃ f : W.carrier →* E.carrier, IsPushoutMap W E f

end Langlands.Endoscopy.Rigid
