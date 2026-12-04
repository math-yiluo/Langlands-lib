import Langlands.BaseChange.CommonShintaniLiftNonvanishing
import Langlands.BaseChange.CentralScalarTranslation

/-! # Central characters on scalar norms in Shintani lifts -/

noncomputable section

universe uG uF uE uV uV' uW

set_option autoImplicit false

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory

section CharacterValues

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {hρ : IsAdmissible ρ}

private theorem hasCharacterValue_leftTranslate_of_scalar {g a : G} {b d : ℂ}
    (hb : HasCharacterValue ρ hρ g b) (ha : ∀ v : V, ρ a v = d • v) :
    HasCharacterValue ρ hρ (a * g) (d * b) :=
  (hasTwistedCharacterValue_one_iff ρ hρ _ _).mp
    (((hasTwistedCharacterValue_one_iff ρ hρ _ _).mpr hb).leftTranslate_of_scalar ha)

end CharacterValues

section CentralCharacter

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type uE} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {σ : E ≃ₐ[F] E} {l n : ℕ}
  [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [TotallyDisconnectedSpace (GeneralLinear n F)]
  [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [TotallyDisconnectedSpace (GeneralLinear n E)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GeneralLinear n F) V} {hπ : IsAdmissible π}
  {π' : Representation ℂ (GeneralLinear n F) V'} {hπ' : IsAdmissible π'}
  {τ : Representation ℂ (GeneralLinear n E) W} {hτ : IsAdmissible τ}
  {A A' : SigmaIntertwiner σ n τ} {c c' : ℂ}
  {χ : Subgroup.center (GeneralLinear n F) →* ℂˣ}
  {χ' : Subgroup.center (GeneralLinear n F) →* ℂˣ}
  {ξ : Subgroup.center (GeneralLinear n E) →* ℂˣ}

/-- With one nonzero regular norm value, the central character of a
Shintani lift equals that downstairs composed with the scalar field norm. -/
theorem IsShintaniLift.centralCharacter_eq_norm
    (hLift : IsShintaniLift σ l π hπ τ hτ A c) (hE : IsCyclicAlgebra σ l)
    (hχ : HasCentralCharacterRep π χ) (hξ : HasCentralCharacterRep τ ξ)
    {δ : GeneralLinear n E} {γ : GeneralLinear n F}
    (hδγ : IsNormAssociated σ l δ γ) (hγ : IsRegularSemisimple γ)
    {b : ℂ} (hb : b ≠ 0) (hval : HasCharacterValue π hπ γ b) (z : Eˣ) :
    ξ (GeneralLinear.scalarToCenter z) =
      χ (GeneralLinear.scalarToCenter (Units.map (Algebra.norm F : E →* F) z)) := by
  let zF := Units.map (Algebra.norm F : E →* F) z
  obtain ⟨a, ha, hat⟩ := hLift.2 δ γ hδγ hγ
  rw [ha.unique hval] at hat
  obtain ⟨a', ha', hat'⟩ := hLift.2 _ _ (hδγ.scalar_mul hE z)
    (isRegularSemisimple_scalar_mul hγ zF)
  have hvalF := hasCharacterValue_leftTranslate_of_scalar hval (hχ (GeneralLinear.scalarToCenter zF))
  have hvalE := hat.leftTranslate_of_scalar (hξ (GeneralLinear.scalarToCenter z))
  rw [ha'.unique hvalF] at hat'
  apply Units.ext
  apply mul_right_cancel₀ (mul_ne_zero hLift.1 hb)
  calc
    _ = c * ((χ (GeneralLinear.scalarToCenter zF) : ℂ) * b) := hvalE.unique hat'
    _ = _ := by ring

/-- The central characters of two representations sharing an irreducible
Shintani lift agree on all scalar norms when a reference value is nonzero. -/
theorem IsShintaniLift.centralCharacters_agree_on_norms
    (hLift : IsShintaniLift σ l π hπ τ hτ A c)
    (hLift' : IsShintaniLift σ l π' hπ' τ hτ A' c') (hE : IsCyclicAlgebra σ l)
    (hI : τ.IsIrreducible) (hχ : HasCentralCharacterRep π χ) (hχ' : HasCentralCharacterRep π' χ')
    {δ : GeneralLinear n E} {γ : GeneralLinear n F}
    (hδγ : IsNormAssociated σ l δ γ) (hγ : IsRegularSemisimple γ)
    (hval : ∃ b : ℂ, b ≠ 0 ∧ HasCharacterValue π hπ γ b) (z : Eˣ) :
    χ (GeneralLinear.scalarToCenter (Units.map (Algebra.norm F : E →* F) z)) =
      χ' (GeneralLinear.scalarToCenter (Units.map (Algebra.norm F : E →* F) z)) := by
  obtain ⟨ξ, ⟨_, hξ⟩, _⟩ := admissibleSchur_centralCharacter τ hτ hI
  obtain ⟨b', hb', hval'⟩ := commonShintaniLiftNonvanishing F E σ l n V V' W
    π hπ π' hπ' τ hτ hI A A' c c' hLift hLift' δ γ hδγ hγ hval
  obtain ⟨b, hb, hval⟩ := hval
  exact (hLift.centralCharacter_eq_norm hE hχ hξ hδγ hγ hb hval z).symm.trans
    (hLift'.centralCharacter_eq_norm hE hχ' hξ hδγ hγ hb' hval' z)

end CentralCharacter

/-- A Shintani lift with a nonzero regular norm value has central
character given on scalars by the downstairs central character and field norm. -/
def ShintaniCentralCharacterOnNormsStatement : Prop :=
  ∀ (F : Type uF) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (E : Type uE) [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    (σ : E ≃ₐ[F] E) (l n : ℕ)
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
    [TotallyDisconnectedSpace (GeneralLinear n E)]
    (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (W : Type uW) [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (τ : Representation ℂ (GeneralLinear n E) W) (hτ : IsAdmissible τ)
    (A : SigmaIntertwiner σ n τ) (c : ℂ)
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (ξ : Subgroup.center (GeneralLinear n E) →* ℂˣ),
    IsCyclicAlgebra σ l → IsShintaniLift σ l π hπ τ hτ A c →
    HasCentralCharacterRep π χ → HasCentralCharacterRep τ ξ →
    ∀ (δ : GeneralLinear n E) (γ : GeneralLinear n F),
      IsNormAssociated σ l δ γ → IsRegularSemisimple γ →
      (∃ b : ℂ, b ≠ 0 ∧ HasCharacterValue π hπ γ b) →
      ∀ z : Eˣ, ξ (GeneralLinear.scalarToCenter z) =
        χ (GeneralLinear.scalarToCenter (Units.map (Algebra.norm F : E →* F) z))

theorem shintaniCentralCharacterOnNorms : ShintaniCentralCharacterOnNormsStatement := by
  intro F _ _ _ E _ _ _ _ σ l n _ _ _ _ _ _ V _ _ W _ _
    π hπ τ hτ A c χ ξ hE hLift hχ hξ δ γ hAssoc hReg
  rintro ⟨b, hb, hValue⟩ z
  exact hLift.centralCharacter_eq_norm hE hχ hξ hAssoc hReg hb hValue z

end Langlands.BaseChange
