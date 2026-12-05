import Langlands.Automorphic.GeneralLinearCuspidalDatumPacket
import Langlands.Global.GeneralLinearStandardFamilyBlockHeights
import Langlands.Global.AdelicCompactHeightWavePacketGramCoordinates
import Langlands.Global.AdelicParabolicConstantTermGrowth

/-! # Pseudo-Eisenstein packets of a cuspidal datum as compact-height wave packets

For a cuspidal datum of `GL_n` with block shape `B`, the projected height vector of the block
parabolic is a linear function of the Mellin height coordinates of any spectral coordinates of
the standard parabolic of `B` that are dual to a coordinate map of the relative positive split
subgroup. The linear map is injective, so a smooth compactly supported profile of the projected
heights is a smooth compactly supported profile of the Mellin coordinates. With it, the
pseudo-Eisenstein packet of a section is the compact-height wave packet of the standard
parabolic family, wherever the defining Eisenstein terms converge absolutely. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  GeneralLinearGroupPoints GeneralLinearStandardFamily Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicBlockParabolic Langlands.Global.AdelicBlockDeterminantCharacter
  Langlands.Global.PrimitiveAdelicHeight Langlands.Global.PositiveRealTorus
  Langlands.Global.AdelicBlockEisensteinGeometry
open Langlands.Global.RankinSelbergGlobal.Unfolding (rationalSubgroupEquiv
  adelicEquiv_rationalSubgroupEquiv)

section General

variable {F : Type} [Field F] [NumberField F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine Q.X.left]
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {m : ℕ}

omit [IsAffine G.X.left] [IsAffine Q.X.left] [IsClosedImmersion q.hom.hom.left] in
/-- The pairing of `e t` with the Iwasawa height is the Euclidean inner product of `t` with the
Mellin height coordinates of `e`. -/
theorem realParameterPairing_eq_inner_mellinHeightCoordinates (hK : IsIwasawaCompact q K)
    (e : (Fin m → ℝ) →ₗ[ℝ] RealCharacterParameter F Q) (t : Fin m → ℝ)
    (g : AdelicGroupPoints F G) :
    realParameterPairing F Q (e t) (hK.height g) =
      inner ℝ (WithLp.toLp 2 t : EuclideanSpace ℝ (Fin m)) (hK.mellinHeightCoordinates e g) := by
  classical
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    ((LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) (hK.height g)).comp
      (realParameterPairing F Q)).comp e
  let B := Pi.basisFun ℝ (Fin m)
  have hL : L t = ∑ i, t i * L (Pi.single i 1) := by
    conv_lhs => rw [← B.sum_repr t]
    simp [B, map_sum, map_smul, smul_eq_mul]
  simpa [L, IsIwasawaCompact.mellinHeightCoordinates, PiLp.inner_apply,
    RCLike.inner_apply, mul_comm] using hL

end General

variable {F : Type} [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "GLG" => groupScheme (Fin n) (CommRingCat.of F)
local notation "Bd" => cuspidalDatumShape d hd
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "P" =>
  StandardParabolicFamily.P (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "p" =>
  StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "l" =>
  StandardParabolicFamily.l (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "Brel" => relativePositiveSubgroup (l ≫ p)
  (StandardParabolicFamily.a (family F n) (blockIndex F n (cuspidalDatumShape d hd)))

private local instance datumWavePacketGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance datumWavePacketGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

section Heights

variable {d hd}

private theorem log_blockDeterminantNorm_choose
    (hK : IsIwasawaCompact p (standardCompactPoints F n)) (g : AdelicGroupPoints F GLG)
    (h : ∃ q : Full F Bd, ∃ c ∈ standardCompact F n, q.val * c = adelicHomeomorph F n g)
    (j : Fin k) :
    Real.log ((blockDeterminantNorm F Bd j ((Bd).leviProjection (Adeles F) h.choose) : ℝ≥0) :
      ℝ) = hK.height g (blockCharacter F Bd j) :=
  h.choose_spec.elim fun _ hc => (height_blockCharacter hK g h.choose hc.1 hc.2 j).symm

variable (d hd)

/-- On the scheme points of `GL_n`, the height vector of the block parabolic of the datum is the
Iwasawa height of the standard parabolic of the block index, evaluated at the block determinant
characters. -/
theorem cuspidalDatumHeight_adelicHomeomorph
    (hK : IsIwasawaCompact p (standardCompactPoints F n)) (g : AdelicGroupPoints F GLG) :
    cuspidalDatumHeight d hd (adelicHomeomorph F n g) =
      fun j => hK.height g (blockCharacter F Bd j) := by
  funext j
  exact log_blockDeterminantNorm_choose hK g _ j

/-- The `j`-th coordinate of the projected height vector is the pairing of the centred block
parameter `χ_j - (n_j / n) ∑_i χ_i` with the Iwasawa height. -/
theorem cuspidalDatumCentreProjection_height
    (hK : IsIwasawaCompact p (standardCompactPoints F n)) (g : AdelicGroupPoints F GLG)
    (j : Fin k) :
    cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) j =
      realParameterPairing F P (relativeBlockParameter F Bd j) (hK.height g) := by
  rw [cuspidalDatumHeight_adelicHomeomorph d hd hK g, realParameterPairing_relativeBlockParameter]
  have hn : (∑ i, ((d i + 1 : ℕ) : ℝ)) = (n : ℝ) := by
    rw [← Nat.cast_sum, hd]
  have hs : ((Bd).size j : ℝ) = ((d j + 1 : ℕ) : ℝ) := rfl
  simp only [cuspidalDatumCentreProjection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hn, hs]
  change _ = _ - _ * ∑ i : Fin k, hK.height g (blockCharacter F Bd i)
  ring

end Heights

section Coordinates

/-- **Coordinates of the projected heights.** Let `eJ` be spectral coordinates of the standard
parabolic of the block index with values in its relative parameter space, dual to a
homeomorphism `xJ` of the relative positive split subgroup onto `ℝ^{nJ}`. Then there is an
injective linear map `Φ : ℝ^{nJ} → ℝ^k` that carries the Mellin height coordinates of `eJ` to the
projected height vector of the datum. -/
theorem exists_cuspidalDatumCoordinates {nJ : ℕ}
    (hK : IsIwasawaCompact p (standardCompactPoints F n))
    (rJ : Fin nJ ≃ (family F n).relativeSimpleRoots J)
    (eJ : (Fin nJ → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (xJ : Brel ≃ₜ EuclideanSpace ℝ (Fin nJ))
    (hRel : ∀ u, eJ u ∈ relativeParameterSpace (F := F) p)
    (hDual : (family F n).IsRelativeSplitDual J eJ xJ) :
    ∃ Φ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k → ℝ), Function.Injective Φ ∧
      ∀ g, cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) =
        Φ (hK.mellinHeightCoordinates eJ g) := by
  have hw (j : Fin k) : ∃ u, eJ u = relativeBlockParameter F Bd j :=
    (family F n).exists_eq_of_relativeSplitDual J rJ eJ xJ xJ.surjective hRel hDual _
      (relativeBlockParameter_mem F Bd j)
  choose w hw using hw
  let Φ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun j =>
      (innerSL ℝ (WithLp.toLp 2 (w j) : EuclideanSpace ℝ (Fin nJ))).toLinearMap
  have hΦ (v : EuclideanSpace ℝ (Fin nJ)) (j : Fin k) :
      Φ v j = inner ℝ (WithLp.toLp 2 (w j) : EuclideanSpace ℝ (Fin nJ)) v := rfl
  refine ⟨Φ, ?_, fun g => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    refine (xJ.surjective v).elim fun b hb => ?_
    subst hb
    have h0 : characterLog F P ((family F n).relativeParabolicSplitPoint J b) = 0 := by
      apply characterLog_relativeParabolicSplitPoint_eq_zero F Bd b
      intro j
      rw [← hw j, hDual b (w j), ← hΦ, hv]
      rfl
    have h1 := hDual b (WithLp.ofLp (xJ b))
    rw [h0, map_zero, WithLp.toLp_ofLp] at h1
    exact inner_self_eq_zero.mp h1.symm
  · funext j
    rw [cuspidalDatumCentreProjection_height d hd hK g j, ← hw j,
      realParameterPairing_eq_inner_mellinHeightCoordinates, hΦ]

end Coordinates

section Packet

/-- The profile in Mellin height coordinates attached to a profile `h₀` of the projected height
vector of the datum through a linear map `Φ` from the Mellin coordinates to the projected heights:
`v ↦ h₀ (Φ v)`. -/
def cuspidalDatumMellinProfile {nJ : ℕ} (Φ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k → ℝ))
    (h₀ : (Fin k → ℝ) → ℂ) : EuclideanSpace ℝ (Fin nJ) → ℂ :=
  fun v => h₀ (Φ v)

theorem cuspidalDatumMellinProfile_apply {nJ : ℕ}
    (Φ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k → ℝ)) (h₀ : (Fin k → ℝ) → ℂ)
    (v : EuclideanSpace ℝ (Fin nJ)) : cuspidalDatumMellinProfile Φ h₀ v = h₀ (Φ v) :=
  rfl

/-- For injective `Φ`, the Mellin profile of a smooth compactly supported `h₀` is smooth with
compact support. -/
theorem cuspidalDatumMellinProfile_contDiff_hasCompactSupport {nJ : ℕ}
    {Φ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k → ℝ)} (hΦi : Function.Injective Φ)
    {h₀ : (Fin k → ℝ) → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h₀) (hs : HasCompactSupport h₀) :
    ContDiff ℝ (⊤ : ℕ∞) (cuspidalDatumMellinProfile Φ h₀) ∧
      HasCompactSupport (cuspidalDatumMellinProfile Φ h₀) :=
  ⟨hh.comp (LinearMap.toContinuousLinearMap Φ).contDiff,
    hs.comp_isClosedEmbedding
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hΦi))⟩

/-- **The datum packet is a compact-height wave packet.** Let `Φ` be an injective linear map
carrying the Mellin height coordinates of `eJ` to the projected height vector of the datum. Let
`φ` be a function on `GL_n(𝔸)` whose transport to the scheme points is left invariant under
`U(𝔸) M(F)` for the standard parabolic `P = M U` of the block index, and let `h₀` be smooth with
compact support. Then at every point `g` where the defining Eisenstein terms of `φ` at the real
parameter `eJ σ` are absolutely summable, the compact-height wave packet of `φ` with profile
`cuspidalDatumMellinProfile Φ h₀ = h₀ ∘ Φ` equals the pseudo-Eisenstein packet
`cuspidalDatumPacket d hd φ h₀`. -/
theorem compactHeightWavePacket_eq_cuspidalDatumPacket {nJ : ℕ}
    (hK : IsIwasawaCompact p (standardCompactPoints F n))
    (eJ : (Fin nJ → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
    (Φ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k → ℝ)) (hΦi : Function.Injective Φ)
    (hΦ : ∀ g, cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) =
      Φ (hK.mellinHeightCoordinates eJ g))
    (φ : AdelicGL F n → ℂ)
    (hφ : IsLeftInvariantUnder F GLG
      (parabolicQuotientSubgroup F p ((family F n).iU J) l) fun x => φ (adelicHomeomorph F n x))
    {h₀ : (Fin k → ℝ) → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h₀) (hs : HasCompactSupport h₀) :
    ∀ (σ : Fin nJ → ℝ) (g : AdelicGroupPoints F GLG),
        Summable (fun a => ‖hK.eisensteinTerm (fun x => φ (adelicHomeomorph F n x))
          (realToComplexParameter P (eJ σ)) g a‖) →
        hK.compactHeightWavePacket (fun x => φ (adelicHomeomorph F n x)) eJ σ
            (cuspidalDatumMellinProfile Φ h₀) g =
          cuspidalDatumPacket d hd φ h₀ (adelicHomeomorph F n g) := by
  classical
  let ψ : AdelicGroupPoints F GLG → ℂ := fun x => φ (adelicHomeomorph F n x)
  let fJ : EuclideanSpace ℝ (Fin nJ) → ℂ := cuspidalDatumMellinProfile Φ h₀
  obtain ⟨hfJ, hsJ⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport hΦi hh hs
  intro σ g hg
  let : Countable (rationalSubgroup F GLG) :=
    EisensteinConstantTerm.countable_rationalSubgroup_ambient
  let : Countable (ParabolicRationalCosets F p) := inferInstance
  have hW := hK.mellinWeightedSection_compactHeight ψ eJ σ hfJ hsJ
  have hf := hK.mellinWeightedSection_isLeftInvariantUnder_parabolicQuotient
    ((family F n).iU J) l ((family F n).isUnipotentRadical J).1.isUnipotent hφ
    (realToComplexParameter P (eJ σ)) ((2 * Real.pi) • eJ) volume
    (compactHeightSpectralCoefficient fJ σ)
  have hfr := (family F n).isLeftInvariantUnder_rationalImage_of_le le_rfl hf
  change hK.shiftedEisensteinWavePacket ψ _ _ volume _ g = _
  rw [hK.shiftedEisensteinWavePacket_eq_tsum_mellinWeightedSection ψ _ _ volume _ hW.1 g hg]
  unfold cuspidalDatumPacket
  rw [← (parabolicCosetsEquiv (F := F) Bd).tsum_eq]
  refine tsum_congr fun a => ?_
  dsimp only
  set e := parabolicCosetsEquiv (F := F) Bd with he_def
  have he : e a = Quotient.mk _ (rationalSubgroupEquiv F n (Quotient.out a)) := by
    conv_lhs => rw [← Quotient.out_eq a]
    rfl
  have hrel : rationalSubgroupEquiv F n (Quotient.out a) * (Quotient.out (e a))⁻¹ ∈
      (Bd).parabolic F := by
    have h := Quotient.exact ((Quotient.out_eq (e a)).trans he)
    exact (QuotientGroup.rightRel_apply).mp h
  let ch := (rationalSubgroupEquiv F n).symm
    ((Quotient.out (e a)) * (rationalSubgroupEquiv F n (Quotient.out a))⁻¹)
  have hch_eq : rationalSubgroupEquiv F n ch =
      Quotient.out (e a) * (rationalSubgroupEquiv F n (Quotient.out a))⁻¹ :=
    MulEquiv.apply_symm_apply _ _
  have hch : ch ∈ parabolicRationalSubgroup F p := by
    rw [mem_parabolicRationalSubgroup_blockIndex_iff Bd, hch_eq]
    have := inv_mem hrel
    rwa [mul_inv_rev, inv_inv] at this
  have hchim : (ch : AdelicGroupPoints F GLG) ∈ rationalImage F p := by
    have h := hch
    rw [parabolicRationalSubgroup, Subgroup.mem_subgroupOf] at h
    refine h.elim fun y hy => hy.1.elim fun z hz => ⟨z, ?_⟩
    change AdelicGroupPoints.map F P GLG p (AdelicGroupPoints.rational F P z) = _
    rw [hz]
    exact hy.2
  have hx : AdelicGL.rational F n (Quotient.out (e a)) * adelicHomeomorph F n g =
      adelicHomeomorph F n ((ch : AdelicGroupPoints F GLG) *
        ((Quotient.out a : rationalSubgroup F GLG) * g)) := by
    have hout : Quotient.out (e a) =
        rationalSubgroupEquiv F n ch * rationalSubgroupEquiv F n (Quotient.out a) := by
      rw [hch_eq, inv_mul_cancel_right]
    rw [hout, map_mul, adelicEquiv_rationalSubgroupEquiv,
      adelicEquiv_rationalSubgroupEquiv, map_mul, map_mul, mul_assoc]
    rfl
  rw [hx, hΦ, ← hfr _ hchim, hW.2, mul_comm]
  rfl

end Packet

end Langlands.Automorphic.DiscreteHeckeIsolation
