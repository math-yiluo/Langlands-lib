import Langlands.Endoscopy.CoTempered.MixedPairMatch
import Langlands.Endoscopy.CoTempered.MixedPairRowLift
import Langlands.Endoscopy.CoTempered.MixedPairDescent
import Langlands.Endoscopy.TwistedGL.NormalizedArthurProof
import Langlands.Endoscopy.TwistedGL.StringProjectionProof
import Langlands.Endoscopy.TwistedGL.LanglandsProjectionProof

/-! # The twisted value on unitary row quotients of strings is Arthur's action -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
open Langlands.Classification Whittaker Langlands.LocalFactor CommonClosure

universe u l

section Core

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ)

local notation "𝕋" => fieldData F E
local notation "𝔼" => E.asPadicField (p := p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Let `J₀` be unitary irreducible quotients of the rows of a string array, with Arthur's
normalized twisted automorphisms `act i` presented by block equivalences `e`, and let
`ι : W ≅ I(J₀, 0)` with `W` irreducible carrying Arthur's normalized action `actW`. Then
the twisted value with block equivalences `e` at the exponent `0` exists, and every such
value is `actW` transported along `ι`. -/
theorem twistedValue_eq_arthur (ψW : AdditiveCharacter F E) (hψ : ∀ x, ψW (σ x) = ψW x)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar 𝕋 ψW) {N : ℕ} (hn : 0 < N)
    {D : BlockShape N} (hD : ∀ i, 0 < D.size i)
    {w : Equiv.Perm (Fin D.length)} (hw : ∀ i, (w⁻¹ i).rev = i)
    (A : TwistedGL.Strings D) (τ : A.Series.{u,l} 𝔼) (hds : A.DiscreteSeries 𝔼 τ)
    {J₀ : NormalizedIntertwining.Blocks.{u, max u l} 𝕋 D}
    (hU : TwistedGL.UnitaryRowQuotients.{u,l} 𝔼 D A.rows (A.weightBlocks 𝔼 τ) A.rowWeights J₀)
    (act : ∀ i, J₀ i ≃ₗ[ℂ] J₀ i)
    (hact : ∀ i, letI := (fieldData F E).topology
      ∀ g x, act i ((J₀ i).representation g x) =
        (J₀ i).representation (glTwist σ (D.size i) hσ g) (act i x))
    (r : ∀ i, ArthurNormalized.{u,l} σ hσ ψW (J₀ i) (act i))
    (e : TwistedGL.BlockEquivalences 𝕋 D (twistedBlocks.{u,l} σ hσ hc J₀) J₀)
    (he : ∀ i x, e i x = act i x)
    {W : MixedSign.Space.{u, max u l} F E N} {actW : W ≃ₗ[ℂ] W}
    (rW : ArthurNormalized.{u,l} σ hσ ψW W actW)
    (hW : letI := (fieldData F E).topology; W.representation.IsIrreducible)
    {s : Fin D.length → ℂ} (hs : s = 0)
    (ι : letI := (fieldData F E).topology
      W.representation.Equiv (induced 𝕋 D J₀ s).representation) :
    (∃ U, TwistedGL.IsTwistedValue.{u,l,u} 𝔼 (K := F.Carrier) σ hσ hc ψW ν D
        (twistedBlocks.{u,l} σ hσ hc J₀) J₀ s w e U) ∧
      ∀ U, TwistedGL.IsTwistedValue.{u,l,u} 𝔼 (K := F.Carrier) σ hσ hc ψW ν D
        (twistedBlocks.{u,l} σ hσ hc J₀) J₀ s w e U → ∀ x, U (ι x) = ι (actW x) := by
  subst hs
  let := (fieldData F E).topology
  have hmatch := hasTwistedLeviMatch_of_equivalences.{u,l} σ hσ hc hw J₀ e
  obtain ⟨-, ⟨Q₀, hQ₀⟩, ⟨R₀, hR₀, -⟩, ρ, -, -, hmain⟩ :=
    TwistedGL.normalizedArthur.{u,l,u} 𝔼 (K := F.Carrier) σ hσ hc ψW ν hn A τ w hψ hds
      ⟨J₀, hU, hmatch⟩
  obtain ⟨hSA, -, hanti, hT, -⟩ := TwistedGL.stringProjection.{u,l} 𝔼 ψW ν hn A τ hds
  obtain ⟨hstd, ⟨δ', J', q', hH⟩, hrest⟩ := hmain Q₀ R₀ hQ₀ hR₀
  have hJ' : J' = twistedBlocks.{u,l} σ hσ hc
      (TwistedGL.rowImages.{u,l} 𝔼 D A.rows (A.weightBlocks 𝔼 τ) A.rowWeights Q₀) :=
    eq_of_heq (hH.2.1.symm.trans (thetaBlocks_permuted_heq σ hσ hc hw _))
  subst hJ'
  have hJJ₀ := fun i => ((TwistedGL.langlandsProjectionOrderedRows.{u,l} 𝔼 ψW ν hn D A.rows
    (A.weightBlocks 𝔼 τ) A.rowWeights J₀ hT hSA hU Q₀ hQ₀).1 i).2
  let φ := fun i => SmoothRep.equivOfIso (hJJ₀ i).some
  obtain ⟨β, hβ, hφβ, hP⟩ := exists_isNormalizedLeviQuotient.{u,l} σ hσ hc ψW
    (TwistedGL.imageRowMaps.{u,l} 𝔼 D A.rows (A.weightBlocks 𝔼 τ) A.rowWeights Q₀) hw hD
    (fun i j => (hT i j).1) (fun i j => (hT i j).2.2) hSA (fun i => (hU i).1) φ act hact r
  obtain ⟨-, ⟨V, hV, hVu⟩, hdesc⟩ := (hrest δ' _ q' hH).2.2 _ hP
  have hπ : ∀ i, (permutedBlocks A.secondOrder⁻¹
      (TwistedGL.firstBlocks 𝔼 D A.rows (A.weightBlocks 𝔼 τ)) i).representation.IsIrreducible ∧
      (fieldData F E).IsTempered (permutedBlocks A.secondOrder⁻¹
        (TwistedGL.firstBlocks 𝔼 D A.rows (A.weightBlocks 𝔼 τ)) i).representation :=
    fun i => ⟨(hT _ _).1, (hT _ _).2.2⟩
  have hs : Antitone fun i => (permutedParameter (B := D.flatten A.rows) A.secondOrder⁻¹
      (TwistedGL.firstParameter D A.rows A.rowWeights) i).re := by
    intro a b hab
    simpa only [permutedParameter, inv_inv] using hanti hab
  have hφe : ∀ i x, φ i (twistEquiv.{u,l} σ hσ hc _ (β i) (hβ i) x) = e i (φ i x) :=
    fun i x => (hφβ i x).trans (he i _).symm
  have hφe' : ∀ i x, (φ i).symm (e i x) =
      twistEquiv.{u,l} σ hσ hc _ (β i) (hβ i) ((φ i).symm x) := by
    intro i x
    have h1 := hφβ i ((φ i).symm x)
    have h2 : act i (φ i ((φ i).symm x)) = act i x :=
      congrArg (act i) ((φ i).apply_symm_apply x)
    exact (congrArg (φ i).symm ((he i x).trans (h2.symm.trans h1.symm))).trans
      ((φ i).symm_apply_apply _)
  refine ⟨⟨_, isTwistedValue_transport σ hσ hc ψW ν hw φ hφe hV⟩, fun U hU x => ?_⟩
  have hUV := hVu _ (isTwistedValue_transport σ hσ hc ψW ν hw (fun i => (φ i).symm) hφe' hU)
  have key := rW.eq_of_isArthurDescent_induced hn hW _ _ hπ hs
    (TwistedGL.langlandsProjection.{u,l} 𝔼 D A.rows (A.weightBlocks 𝔼 τ) A.rowWeights Q₀
      A.secondOrder R₀) hstd.2.1
    ((TwistedGL.inducedBlockEquiv (fun i => (φ i).symm) 0).symm.trans ι.symm) V
    (fun Ω T => (hdesc V hV Ω T).1)
    (TwistedGL.inducedBlockEquiv (fun i => (φ i).symm) 0 (ι x))
  rw [← hUV] at key
  change ι.symm ((TwistedGL.inducedBlockEquiv (fun i => (φ i).symm) 0).symm
      ((TwistedGL.inducedBlockEquiv (fun i => (φ i).symm) 0)
        (U ((TwistedGL.inducedBlockEquiv (fun i => (φ i).symm) 0).symm
          ((TwistedGL.inducedBlockEquiv (fun i => (φ i).symm) 0) (ι x)))))) =
    actW (ι.symm ((TwistedGL.inducedBlockEquiv (fun i => (φ i).symm) 0).symm
      ((TwistedGL.inducedBlockEquiv (fun i => (φ i).symm) 0) (ι x)))) at key
  rw [Representation.Equiv.symm_apply_apply, Representation.Equiv.symm_apply_apply] at key
  exact (ι.apply_symm_apply _).symm.trans (congrArg ι ((congrArg ι.symm
    ((TwistedGL.inducedBlockEquiv (fun i => (φ i).symm) 0).symm_apply_apply (U (ι x))).symm).trans
      key))

end Core

end Langlands.Endoscopy.CoTempered.MixedOperators
