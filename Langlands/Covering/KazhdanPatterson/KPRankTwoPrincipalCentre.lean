import Langlands.Covering.KazhdanPatterson.KPRankTwoCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalTransfer
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.AllField.Representation.Classification.SegmentConstituentCentralCharacterProof

/-! # Central characters of rank-two principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0)
  {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The ordinary principal series has the product scalar character. -/
theorem rankTwoLinearPrincipal_scalar (χ : Fin 2 → Fˣ →* ℂˣ) :
    HasScalarCharacter (rankTwoLinearPrincipal χ) scalar (χ 0 * χ 1) := by
  have h (i : Fin 2) : HasScalarCharacter (rankTwoLines χ i) scalar (χ i) := by
    intro a v
    change (χ i (determinant (scalar a : GeneralLinear 1 F)) : ℂ) • v = _
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
  rw [← Fin.prod_univ_two χ]
  exact (LocalFieldData.ofInstances F).hasScalarCharacter_normalizedProductInduced (singletons 2)
    (V := fun _ => ℂ) (σ := rankTwoLines χ) (c := χ) h

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- Restriction of the covered torus character to the centre of the ambient cover. -/
def rankTwoAmbientCharacter : Subgroup.center σ.Extension →* ℂˣ :=
  P.centralCharacter.comp ((Subgroup.inclusion (center_le_leviPreimage (singletons 2) σ)).codRestrict
    _ (fun z => Subgroup.mem_center_iff.mpr fun x =>
      Subtype.ext (Subgroup.mem_center_iff.mp z.property x.val)))

/-- The restriction acts on the full induced representation. -/
theorem rankTwoAmbientCharacter_action :
    letI := D.topology
    HasScalarCharacter (P.principalSeries hn).obj.representation
      (Subgroup.center σ.Extension).subtype P.rankTwoAmbientCharacter := by
  let := D.topology
  apply kpNormalizedInduction_hasCentralCharacter σ D hn ε (singletons 2)
    P.rankTwoAmbientCharacter P.torusRepresentation
  intro z v
  exact P.torusRepresentation_apply_center
    ⟨⟨z.val, center_le_leviPreimage (singletons 2) σ z.property⟩,
      Subgroup.mem_center_iff.mpr fun x => Subtype.ext (Subgroup.mem_center_iff.mp z.property x.val)⟩ v

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

/-- On scalar powers the genuine character is the product of the two parameters. -/
theorem rankTwoAmbientCharacter_power (z : Fˣ) :
    P.rankTwoAmbientCharacter ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩ =
      (P.rankTwoParameter H hσ hA 0 * P.rankTwoParameter H hσ hA 1) z := by
  refine Eq.trans ?_ (P.rankTwoParameter_mul H hσ hA (fun _ => z))
  apply congrArg P.centralCharacter
  apply Subtype.ext
  apply Subtype.ext
  change sectionMap σ (scalar (z ^ n)) = sectionMap σ (diagonalUnits (fun _ : Fin 2 => z ^ n))
  rw [diagonalUnits_const_eq_scalar]

include hn in
/-- Matching the parameter product suffices to prescribe the full genuine central character. -/
theorem rankTwoAmbientCharacter_eq
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (he : ∀ a, ω ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
    (hp : ∀ z : Fˣ, ω ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩ =
      (P.rankTwoParameter H hσ hA 0 * P.rankTwoParameter H hσ hA 1) z) :
    P.rankTwoAmbientCharacter = ω := by
  have ht (a : rootsOfUnity n F) :
      (P.rankTwoParameter H hσ hA 0 * P.rankTwoParameter H hσ hA 1) a = 1 := by
    rw [MonoidHom.mul_apply, P.rankTwoParameter_root H hσ hA, P.rankTwoParameter_root H hσ hA, one_mul]
  exact (rankTwo_centralCharacter_existsUnique hn hA H σ hσ hskew hrad ε _ ht).unique
    ⟨P.coefficient, P.rankTwoAmbientCharacter_power H hσ hA⟩ ⟨he, hp⟩

end KPPrincipalSeriesCharacter
end Langlands.KazhdanPatterson
