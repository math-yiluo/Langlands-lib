import Langlands.Representation.RealReductive.CartanRootSpaceFinrankProof
import Langlands.Representation.RealReductive.IdentityComponentCompactCartanFormula
import Langlands.Representation.RealReductive.ZeroGroupNumeratorTranscription
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.IdentityComponentRegularCharacterTransferProof
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionProof
import Langlands.Representation.RealReductive.EllipticCartanSubgroupExpProof
import Langlands.Representation.RealReductive.EllipticCartanWeylSignProof

/-!
# Transcription of the compact Cartan formula from `(⁰G)⁰` to the signed numerator on `G`

`LimitOfDiscreteSeriesNumeratorTranscriptionStatement R` starts from the character formula on a
compact Cartan subalgebra of the identity component of `⁰G` and asks for the signed alternating
expansion on the ρ-cover of an elliptic Cartan subgroup of `G`. It follows in two steps:

1. `isCompactCartanCharacterFormula_of_identityComponent` moves the formula from the
   identity-component group of `R₀ = R.zeroReductive hR` to `R₀` itself, on the subalgebra
   `R₀.identityComponentSubalgebra 𝔱` (same elements of `𝔸`);
2. `zeroGroupNumeratorTranscription` writes the formula for `R₀` on the ρ-cover of the Cartan
   subgroup of `𝔥`; it assumes `EllipticCartanSubgroupExpStatement R`,
   `EllipticCartanWeylSignStatement R` and `CartanRootSpaceFinrankStatement R`, which hold for
   every `R` (`ellipticCartanSubgroupExp`, `ellipticCartanWeylSign`, and
   `cartanRootSpaceFinrank` from `finrank_cartanRootSpace_eq_one`).

So `limitOfDiscreteSeriesNumeratorTranscription` proves the transcription statement for every `R`.
With the transfer `identityComponentRegularCharacterTransfer` and the reduction
`limitOfDiscreteSeriesCartanNumeratorReduction`, this gives
`LimitOfDiscreteSeriesCartanNumeratorStatement R` from
`LimitOfDiscreteSeriesCompactCartanCharacterStatement` for the identity component of `⁰G`
(`limitOfDiscreteSeriesCartanNumerator_of_compactCartanCharacter`, and its split-rank-at-most-one
form).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The transcription input of `LimitOfDiscreteSeriesCartanNumeratorReductionStatement`**: the
compact-Cartan formula on the identity component of `⁰G` gives the signed numerator on the
ρ-cover of an elliptic Cartan subgroup of `G`. -/
theorem limitOfDiscreteSeriesNumeratorTranscription (R : RealReductiveGroup 𝔸 G) :
    LimitOfDiscreteSeriesNumeratorTranscriptionStatement R := by
  intro hconn hR R₀ 𝔥 h𝔥 P hP hconn₀ Θ 𝔱 lam₀ Δ hcc _ hform h𝔱 P₀ hP₀ hΔ
  have hform' := R₀.isCompactCartanCharacterFormula_of_identityComponent 𝔱 lam₀ Δ Θ hform
  have hΔ' : ∀ α' : R₀.identityComponentSubalgebra 𝔱 →ₗ[ℝ] ℂ,
      α' ∈ (fun x => x ∘ₗ ((R₀.identityComponentSubalgebraEquiv 𝔱).symm :
        R₀.identityComponentSubalgebra 𝔱 →ₗ[ℝ] 𝔱)) '' Δ ↔
        ∃ α ∈ P₀, ∀ (X : R₀.identityComponentSubalgebra 𝔱) (Y : 𝔥),
          ((X : R₀.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) → α' X = α Y := by
    intro α'
    constructor
    · rintro ⟨β, hβ, rfl⟩
      obtain ⟨α, hα, hβα⟩ := (hΔ β).1 hβ
      exact ⟨α, hα, fun X Y hXY =>
        hβα ((R₀.identityComponentSubalgebraEquiv 𝔱).symm X) Y hXY⟩
    · rintro ⟨α, hα, hα'⟩
      refine ⟨α'.comp
          ((R₀.identityComponentSubalgebraEquiv 𝔱 : 𝔱 →ₗ[ℝ] R₀.identityComponentSubalgebra 𝔱)),
        (hΔ _).2 ⟨α, hα, fun X Y hXY =>
          hα' (R₀.identityComponentSubalgebraEquiv 𝔱 X) Y hXY⟩, ?_⟩
      ext X
      simp
  obtain ⟨lam, hlam, hnum⟩ := zeroGroupNumeratorTranscription R (ellipticCartanSubgroupExp R)
    (ellipticCartanWeylSign R) (cartanRootSpaceFinrank R) hconn 𝔥 h𝔥 P hP hconn₀ Θ (R₀.identityComponentSubalgebra 𝔱)
    _ _ (R₀.isCompactCartan_identityComponentSubalgebra 𝔱 hcc) hform'
    (fun X => h𝔱 ((R₀.identityComponentSubalgebraEquiv 𝔱).symm X)) P₀ hP₀ hΔ'
  refine ⟨lam, fun X Y hXY => ?_, hnum⟩
  have := hlam (R₀.identityComponentSubalgebraEquiv 𝔱 X) Y hXY
  rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this

/-! ### Assembly -/

/-- **Part (a″) from the character formula of the limits on `(⁰G)⁰`**: if
`LimitOfDiscreteSeriesCompactCartanCharacterStatement` holds for the identity component of `⁰G`
(whenever `R` has connected real points), then `LimitOfDiscreteSeriesCartanNumeratorStatement R`
holds. -/
theorem limitOfDiscreteSeriesCartanNumerator_of_compactCartanCharacter
    (R : RealReductiveGroup 𝔸 G)
    (hST : ∀ hconn : R.IsConnectedRealPoints,
      LimitOfDiscreteSeriesCompactCartanCharacterStatement.{u, v, w}
        (R.zeroReductive (connectedRealPointsInnerType 𝔸 G R hconn)).identityComponent) :
    LimitOfDiscreteSeriesCartanNumeratorStatement.{u, v, w} R :=
  limitOfDiscreteSeriesCartanNumeratorReduction R hST (identityComponentRegularCharacterTransfer R)
    (limitOfDiscreteSeriesNumeratorTranscription R)

/-- **Part (a″) for split rank at most one**:
`LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement R` implies
`LimitOfDiscreteSeriesCartanNumeratorRankOneStatement R`. -/
theorem limitOfDiscreteSeriesCartanNumeratorRankOne_of_compactCartanCharacter
    (R : RealReductiveGroup 𝔸 G)
    (hST : LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement.{u, v, w} R) :
    LimitOfDiscreteSeriesCartanNumeratorRankOneStatement.{u, v, w} R :=
  limitOfDiscreteSeriesCartanNumeratorRankOneReduction R hST
    (identityComponentRegularCharacterTransfer R)
    (limitOfDiscreteSeriesNumeratorTranscription R)

end Langlands.RealReductive
