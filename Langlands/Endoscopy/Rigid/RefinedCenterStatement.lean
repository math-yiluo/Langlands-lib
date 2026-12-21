import Langlands.Endoscopy.Rigid.RefinedCenter

/-! # Statements: the isogeny `Z(Ĝ̄)⁺ → Z(Ĝ)^Γ` (Kaletha 2016, §5.3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

/-- The image of `Z(Ĝ̄)⁺` in `Z(Ĝ)` is `Γ`-fixed (the defining property of `Z(Ĝ̄)⁺` as the preimage
of `Z(Ĝ)^Γ`), and the identity component `Z(Ĝ̄)⁺∘` maps into `Z(Ĝ)^{Γ,∘}`, so that the isogeny
induces a map `π₀(Z(Ĝ̄)⁺) → π₀(Z(Ĝ)^Γ)`. -/
def CenterImageStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] (X : ReductiveObject F)
    (hX : X.IsValid K) (s : ReductiveDualPlus hX),
    IsGaloisFixedCenter (centerImage s) ∧
      (IsInIdentityComponent s → IsInFixedIdentityComponent (centerImage s))

/-- The map `Z(Ĝ̄)⁺ → Z(Ĝ)^Γ` is surjective (Kaletha 2016, §5.3: every endoscopic datum with
`s ∈ Z(Ĥ)^Γ` comes from a refined one). -/
def CenterImageSurjectiveStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] (X : ReductiveObject F)
    (hX : X.IsValid K) (s : ReductiveCenterDual hX),
    IsGaloisFixedCenter s → ∃ t : ReductiveDualPlus hX, centerImage t = s

end Langlands.Endoscopy.Rigid
