import Langlands.Representation.NormalizedIntertwining.UnnormalizedRegion
import Langlands.Representation.NormalizedIntertwining.UnnormalizedGrowth
import Langlands.Representation.NormalizedIntertwining.UnnormalizedSquaredModulus

/-!
# Convergence and local domination of the unnormalized intertwining integral

For an admissible representation of finite length of the block Levi subgroup, the standard
intertwining integral of each of its unramified twists in the decay region converges at every
vector, and its compact-picture integrands are locally dominated on the decay region. See the
paired Markdown.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped NNReal ENNReal CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Aubert.General
open Langlands.GeneralLinear.PositiveSpherical Langlands.GeneralLinear.IwasawaMinor
open Langlands.Plancherel Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear

universe uF uV

section Convergence

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance convFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance convFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance convFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance convFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance convFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance convGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance convGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} (B : BlockShape N)

local instance convLeviAffineHom : AlgebraicGeometry.IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom

local instance convLeviAffine : AlgebraicGeometry.IsAffine (leviScheme F B).X.left :=
  AlgebraicGeometry.isAffine_of_isAffineHom (leviScheme F B).X.hom

local instance convLeviLocallyOfFiniteType :
    AlgebraicGeometry.LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance

/-- The block determinant norms are continuous on the block Levi. -/
theorem continuous_leviNorms_blockDeterminantCharacter (i : Fin B.length) :
    Continuous (leviNorms F B (blockDeterminantCharacter (CommRingCat.of F.Carrier) B i)) := by
  have h : (leviNorms F B (blockDeterminantCharacter (CommRingCat.of F.Carrier) B i) :
      B.leviSubgroup F.Carrier → ℝ≥0ˣ) =
      fun x => F.canonicalTopologicalData.determinantNormContinuous (B.size i)
        ((B.leviEquivContinuous F.Carrier).symm x i) := by
    funext x
    rw [leviNorms_blockDeterminantCharacter]
    rfl
  rw [h]
  exact (F.canonicalTopologicalData.determinantNormContinuous (B.size i)).continuous.comp
    ((continuous_apply i).comp (B.leviEquivContinuous F.Carrier).symm.continuous)

/-- The norms of all rational characters of the block Levi scheme are continuous. -/
theorem continuous_leviNorms (ψ : rationalCharacters (leviScheme F B)) :
    Continuous (leviNorms F B ψ) := by
  have hψ : ψ ∈ Submodule.span ℤ
      (Set.range (blockDeterminantBasis B (CommRingCat.of F.Carrier))) := by
    rw [(blockDeterminantBasis B (CommRingCat.of F.Carrier)).span_eq]
    exact Submodule.mem_top
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [blockDeterminantBasis_apply]
    exact continuous_leviNorms_blockDeterminantCharacter F B i
  | zero =>
    have h : (leviNorms F B 0 : B.leviSubgroup F.Carrier → ℝ≥0ˣ) = fun _ => 1 := by
      funext x
      change (rationalNormCharacters (leviScheme F B) 0).toMul _ = 1
      rw [map_zero]
      rfl
    rw [h]
    exact continuous_const
  | add x y _ _ hx hy =>
    have h : (leviNorms F B (x + y) : B.leviSubgroup F.Carrier → ℝ≥0ˣ) =
        fun z => leviNorms F B x z * leviNorms F B y z := by
      funext z
      change (rationalNormCharacters (leviScheme F B) (x + y)).toMul _ = _
      rw [map_add, toMul_add, MonoidHom.mul_apply]
      rfl
    rw [h]
    exact hx.mul hy
  | smul n x _ hx =>
    have h : (leviNorms F B (n • x) : B.leviSubgroup F.Carrier → ℝ≥0ˣ) =
        fun z => leviNorms F B x z ^ n := by
      funext z
      change (rationalNormCharacters (leviScheme F B) (n • x)).toMul _ = _
      rw [map_zsmul, toMul_zsmul, MonoidHom.zpow_apply]
      rfl
    rw [h]
    exact hx.zpow n


section Domination

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))
  [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μF : Measure F.Carrier)
  [μF.IsAddHaarMeasure]

local instance convQuotientMeasurable : MeasurableSpace
    (Plancherel.StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier)
      (targetRadical F B σ)) :=
  borel _

local instance convQuotientBorel : BorelSpace
    (Plancherel.StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier)
      (targetRadical F B σ)) :=
  ⟨rfl⟩

/-- **Convergence.** For coefficients bounded by `C ‖m‖^D`, every unramified twist by a
character of the decay region for `E = (m + 1) D` has full scalar domain for the inversion
measure. -/
theorem scalarDomain_twist_eq_top (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier))
    (D : ℕ) (hcoeff : ∀ (v : A) (ℓ : SmoothDual A.representation), ∃ C : ℝ, 0 < C ∧
      ∀ x : B.leviSubgroup F.Carrier, ‖ℓ.val (A.representation x v)‖ ≤
        C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)
    {χ : unramifiedCharacters (leviNorms F B)} (hχ : χ ∈ decayRegion F B σ ((m + 1) * D)) :
    StandardIntertwining.scalarDomain B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
      (inversionMeasure F.canonicalTopologicalData B μF σ) = ⊤ :=
  scalarDomain_twist_eq_top_of_quotientDecay (h := B.generalSemidirectDecomposition)
    (hU := B.isClosed_unipotentSubgroup F.Carrier) (K := compactOpen F (m + 1))
    (ν := leviNorms F B) (U' := targetRadical F B σ) (hK := isCompact_compactOpen F (m + 1))
    (hPK := exists_parabolic_mul_compactOpen F B) (A := A)
    (qν := inversionMeasure F.canonicalTopologicalData B μF σ)
    (ξ := fun x => residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)
    (hξ := fun _ => pow_nonneg (residueGLNorm_nonneg F _) D) (hcoeff := hcoeff)
    (σ := decayRep F B σ) (hσ := decayRep_spec F B σ)
    (W := decayMajorant F B σ ((m + 1) * D) χ)
    (hW := integrable_decayMajorant F B σ μF ((m + 1) * D) hχ)
    (hdecay := isLocallyUniformQuotientDecayOn_singleton F B σ _ D (fun _ => le_rfl) χ)
    (χ := χ) (hχ := rfl)

/-- **Local domination.** For coefficients bounded by `C ‖m‖^D`, the compact-picture integrands
are locally dominated on the decay region for `E = (m + 1) D`. -/
theorem compactIntegralLocallyDominatedOn_decayRegion
    (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier))
    (D : ℕ) (hcoeff : ∀ (v : A) (ℓ : SmoothDual A.representation), ∃ C : ℝ, 0 < C ∧
      ∀ x : B.leviSubgroup F.Carrier, ‖ℓ.val (A.representation x v)‖ ≤
        C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D) :
    CompactIntegralLocallyDominatedOn B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
      (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
      (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
      (leviNorms F B) (continuous_leviNorms F B) (continuous_sourceProjection F B) A
      (targetRadical F B σ) (inversionMeasure F.canonicalTopologicalData B μF σ)
      (decayRegion F B σ ((m + 1) * D)) := by
  intro f k ℓ χ₀
  obtain ⟨N₀, hN₀, C, hC⟩ := isLocallyUniformQuotientDecayOn_singleton F B σ
    (fun x => residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D) D (fun _ => le_rfl)
    χ₀.val χ₀.val rfl
  have hdec : IsLocallyUniformQuotientDecayOn B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (compactOpen F (m + 1)) (leviNorms F B)
      (targetRadical F B σ) (decayRep F B σ)
      (fun x => residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)
      (decayMajorant F B σ ((m + 1) * D) χ₀.val) (interior N₀) := fun χ₁ hχ₁ =>
    ⟨interior N₀, isOpen_interior.mem_nhds hχ₁, C, fun χ hχ => hC χ (interior_subset hχ)⟩
  have hdom := compactIntegralLocallyDominatedOn_of_quotientDecay
    (h := B.generalSemidirectDecomposition) (hU := B.isClosed_unipotentSubgroup F.Carrier)
    (K := compactOpen F (m + 1)) (ν := leviNorms F B) (U' := targetRadical F B σ)
    (hδ := sourceRadical_isUnimodular F B) (hP := B.isClosed_parabolic F.Carrier)
    (hK := isCompact_compactOpen F (m + 1)) (hPK := exists_parabolic_mul_compactOpen F B)
    (hν := continuous_leviNorms F B) (hr := continuous_sourceProjection F B) (A := A)
    (qν := inversionMeasure F.canonicalTopologicalData B μF σ)
    (ξ := fun x => residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)
    (hξ := fun _ => pow_nonneg (residueGLNorm_nonneg F _) D) (hcoeff := hcoeff)
    (σ := decayRep F B σ) (hσ := decayRep_spec F B σ)
    (W := decayMajorant F B σ ((m + 1) * D) χ₀.val)
    (hW := integrable_decayMajorant F B σ μF ((m + 1) * D) χ₀.2) (hdecay := hdec)
  have hmem : χ₀.val ∈ interior N₀ := mem_interior_iff_mem_nhds.mpr hN₀
  obtain ⟨bound, hint, hev⟩ := hdom f k ℓ ⟨χ₀.val, hmem⟩
  refine ⟨bound, hint, ?_⟩
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
  have h1 : ∀ᶠ y in 𝓝 χ₀.val, ∀ᵐ q ∂(inversionMeasure F.canonicalTopologicalData B μF σ),
      ‖ℓ.val (unramifiedCompactIntegrand B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
        (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
        (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
        (leviNorms F B) (continuous_leviNorms F B) (continuous_sourceProjection F B) A
        (targetRadical F B σ) f k y q)‖ ≤ bound q := by
    filter_upwards [hev, isOpen_interior.mem_nhds hmem] with y hy hyN
    exact hy ⟨y, hyN⟩ rfl
  exact (continuous_subtype_val.tendsto χ₀).eventually h1

end Domination

end Convergence

end Langlands.NormalizedIntertwining.Unnormalized
