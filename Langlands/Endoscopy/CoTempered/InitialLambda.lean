import Langlands.Endoscopy.CoTempered.InitialTensor

/-! # Infinitesimal parameters for the initial segment replacements -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u w

/-- The associated parameter of the exchanged blocks and any segment replacement
along the positive even multiplicity classes have conjugate infinitesimal parameters. -/
def InitialLambdaStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    {N : ℕ} (χ χ' : LRep nonarchimedean (weilSubgroup F E) N) {m : W → ℕ}
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)) (φ : Multiset (W × ℕ))
    (A : Finset W), (∀ b d, (b,1) ∈ φ → (b,d) ∈ φ → Odd d) → A ⊆ initialEven φ →
    InitialFamilyShape F E χ ρ (initialStrings φ) →
    InitialFamilyShape F E χ' ρ (initialTwists φ A) →
    ∃ g : ComplexGL N, ∀ w, g * artinLambda F E χ w = artinLambda F E χ' w * g

end Langlands.Endoscopy.CoTempered
