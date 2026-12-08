import Langlands.Global.GeneralLinearAdjacentSwapHalfModulus
import Langlands.Global.GeneralLinearAdjacentSwapTwistedRestriction
import Langlands.Global.GeneralLinearBlockSection
import Langlands.Automorphic.ContragredientSymmetry
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.Automorphic.CuspidalTwistIdentities

/-! # The normalized Levi slices of the adjacent-swap restriction -/

noncomputable section

universe u v

open NumberField
open scoped Classical BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open Automorphic AdelicBlockParabolic AdelicBlockDeterminantCharacter PrimitiveAdelicHeight
open GeneralLinear (BlockShape)
open GeneralLinearBlockSection
open CuspidalPairEisenstein (dualRealization IsSection IsSphericalSectionOutside)
open CuspidalPairEisenstein.Oneplace (leviEmbedding_rankCast)

variable {F : Type u} [Field F] [NumberField F]
variable {k n : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = n + 1)
variable (j : ℕ) (h : j + 1 < k)

local notation "B" => CuspidalBlockInduction.blockShape hm
local notation "i₀" => (Fin.mk j (Nat.lt_of_succ_lt h) : Fin k)
local notation "i₁" => (Fin.mk (j + 1) h : Fin k)
local notation "P" => CuspidalPairEisenstein.blockShape (m i₀) (m i₁)
local notation "ι" => adjacentSwapMatrixEmbedding B j h (r := m i₀) (t := m i₁) rfl rfl
local notation "s₀" => adjacentSwapRestrictionExponent B j

/-- Pull back a Levi function along insertion of the adjacent pair of
blocks with the other blocks fixed at identity. -/
def adjacentSwapLeviPullback : (FullLevi F B → ℂ) →ₗ[ℂ] FullLevi F P → ℂ :=
  LinearMap.funLeft ℂ ℂ (fun z : FullLevi F P => adjacentSwapLeviPair B j h z)

private theorem adjacentSwapMatrixEmbedding_levi (z : FullLevi F P) :
    ι ((P).leviEmbedding (Adeles F) z) =
      (B).leviEmbedding (Adeles F) (adjacentSwapLeviPair B j h z) := by
  unfold adjacentSwapMatrixEmbedding
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← leviEmbedding_rankCast P]
  exact blockShapeSingleEmbedding_adjacentSwap_leviEmbedding B j h z

private theorem adelicDeterminant_leviEmbedding_rankCast {d e : ℕ} (C : BlockShape d)
    (he : d = e) (χ : HeckeCharacter F) (z : FullLevi F C) :
    χ.adelicDeterminant e ((C.rankCast he).leviEmbedding (Adeles F) z) =
      χ.adelicDeterminant d (C.leviEmbedding (Adeles F) z) := by
  subst e
  rfl

private theorem inv_leviHalfCharacter_mul_restrictionNormPower (z : FullLevi F P) :
    (leviHalfCharacter F P z : ℂ)⁻¹ *
      ((HeckeCharacter.normPower F s₀).adelicDeterminant _ ((P).leviEmbedding (Adeles F) z) : ℂ) =
      (leviHalfCharacter F B (adjacentSwapLeviPair B j h z) : ℂ)⁻¹ := by
  let he := adjacentSwap_merged_size_eq B j h (r := m i₀) (t := m i₁) rfl rfl
  rw [← adelicDeterminant_leviEmbedding_rankCast P he]
  exact inv_leviHalfCharacter_mul_adjacentSwapRestrictionExponent B j h z

private def normalizedLeviSlice {d : ℕ} (C : BlockShape d)
    (φ : AdelicGL F d → ℂ) (l : AdelicGL F d) (z : FullLevi F C) : ℂ :=
  (leviHalfCharacter F C z : ℂ)⁻¹ * φ (C.leviEmbedding (Adeles F) z * l)

private def adjacentSwapCompactArgument
    (κ : standardCompact F (m i₀ + m i₁ + 2)) (l : standardCompact F (n + 1)) :
    standardCompact F (n + 1) :=
  ⟨ι κ.val * l.val, mul_mem
    (adjacentSwapMatrixEmbedding_mem_standardCompact B j h rfl rfl κ.property) l.property⟩

local notation "ψ" => adjacentSwapTwistedRestriction B j h (r := m i₀) (t := m i₁) rfl rfl s₀

private theorem normalizedLeviSlice_twistedRestriction (φ : AdelicGL F (n + 1) → ℂ)
    (κ : standardCompact F (m i₀ + m i₁ + 2)) (l : standardCompact F (n + 1)) :
    normalizedLeviSlice P (ψ φ l.val) κ.val =
      adjacentSwapLeviPullback hm j h
        (normalizedLeviSlice B φ (adjacentSwapCompactArgument hm j h κ l).val) := by
  funext z
  simp only [normalizedLeviSlice, adjacentSwapLeviPullback, LinearMap.funLeft_apply,
    adjacentSwapTwistedRestriction_apply, map_mul,
    normPower_adelicDeterminant_eq_one_of_mem_standardCompact s₀ κ.property,
    mul_one, adjacentSwapMatrixEmbedding_levi, adjacentSwapCompactArgument]
  rw [← mul_assoc, inv_leviHalfCharacter_mul_restrictionNormPower, mul_assoc]

private theorem adjacentSwapLeviPullback_mem_span {V : Fin k → Type v}
    (ev : ∀ i, V i → AdelicGL F (m i + 1) → ℂ) {f : FullLevi F B → ℂ}
    (hf : f ∈ Submodule.span ℂ (Set.range fun v : ∀ i, V i =>
      fun z : FullLevi F B => ∏ i, ev i (v i) (z i))) :
    adjacentSwapLeviPullback hm j h f ∈ Submodule.span ℂ (Set.range fun v : V i₀ × V i₁ =>
      fun z : FullLevi F P => ev i₀ v.1 (z (0 : Fin 2)) * ev i₁ v.2 (z (1 : Fin 2))) := by
  have hf' := Submodule.mem_map_of_mem (f := adjacentSwapLeviPullback hm j h) hf
  rw [Submodule.map_span] at hf'
  refine (Submodule.span_le.mpr ?_) hf'
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  let rest : Finset (Fin k) := (Finset.univ.erase i₀).erase i₁
  let c : ℂ := ∏ i ∈ rest, ev i (v i) 1
  have he :
      adjacentSwapLeviPullback hm j h (fun z => ∏ i, ev i (v i) (z i)) =
        c • (fun z : FullLevi F P => ev i₀ (v i₀) (z (0 : Fin 2)) *
          ev i₁ (v i₁) (z (1 : Fin 2))) := by
    funext z
    let g (i : Fin k) := ev i (v i) (adjacentSwapLeviPair B j h z i)
    have hne : i₁ ≠ i₀ := fun e => Nat.ne_of_gt (Nat.lt_succ_self j) (congrArg Fin.val e)
    have hmem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hrest : (∏ i ∈ rest, g i) = c := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have h₁ := Finset.ne_of_mem_erase hi
      have h₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      unfold g
      rw [adjacentSwapLeviPair_of_ne B j h z i
        (fun e => h₀ (Fin.ext e)) (fun e => h₁ (Fin.ext e))]
    change (∏ i, g i) = c * _
    rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ g hmem]
    change g i₀ * (g i₁ * ∏ i ∈ rest, g i) = _
    rw [hrest]
    simp only [g, adjacentSwapLeviPair_zero, adjacentSwapLeviPair_one]
    ac_rfl
  rw [he]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(v i₀, v i₁), rfl⟩)

variable [CompactSpace (AdeleQuotient F)]

/-- Taking the chosen full-operator contragredient twice recovers the actual
cuspidal realization. -/
theorem dualRealization_dualRealization {d : ℕ} (T : CuspidalOperatorRealization F d) :
    dualRealization (dualRealization T) = T := by
  have h₁ : (dualRealization T).realization.IsContragredientOf T.realization :=
    (cuspidalContragredientExistence F d T).choose_spec
  have h₂ : (dualRealization (dualRealization T)).realization.IsContragredientOf
      (dualRealization T).realization :=
    (cuspidalContragredientExistence F d (dualRealization T)).choose_spec
  have he := h₂.nonempty_equivalence (CuspidalOperatorRealization.isContragredientOf_symm h₁)
  exact Langlands.TraceFormula.cuspidalOperatorRealization_eq_of_realization_eq F
    (cuspidalOperatorMultiplicityOne F d _ _ he)

variable {T : ∀ i, CuspidalOperatorRealization F (m i)}
  {φ : AdelicGL F (n + 1) → ℂ} (l : standardCompact F (n + 1))

set_option maxHeartbeats 1200000 in
/-- The normalized restriction of a block section is a section for the
two cuspidal factors at the adjacent positions. -/
theorem adjacentSwapTwistedRestriction_isSection (hφ : IsBlockSection hm T φ) :
    IsSection (T i₀) (dualRealization (T i₁)) (ψ φ l.val) := by
  obtain ⟨hs, hf, hK⟩ :=
    adjacentSwapTwistedRestriction_regularity B j h rfl rfl s₀ l hφ.1 hφ.2.1 hφ.2.2.1
  refine ⟨hs, hf, hK,
    adjacentSwapTwistedRestriction_unipotent_mul B j h rfl rfl s₀ l.val hφ.2.2.2.1, ?_⟩
  intro κ
  change normalizedLeviSlice P (ψ φ l.val) κ.val ∈ _
  rw [normalizedLeviSlice_twistedRestriction, dualRealization_dualRealization]
  exact adjacentSwapLeviPullback_mem_span hm j h
    (fun i x => ContinuousRationalFunctions.evaluate F (m i + 1)
      ((T i).realization.toContinuous x))
    (hφ.2.2.2.2 (adjacentSwapCompactArgument hm j h κ l))

set_option maxHeartbeats 1200000 in
/-- Restriction also preserves sphericity outside the given set of finite
places, including sphericity of the cusp forms in the Levi slices. -/
theorem adjacentSwapTwistedRestriction_isSphericalSectionOutside {S : Finset (FinitePlace F)}
    (hφ : IsBlockSphericalSectionOutside hm T S φ) :
    IsSphericalSectionOutside (T i₀) (dualRealization (T i₁)) S (ψ φ l.val) := by
  refine ⟨?_, ?_⟩
  · intro v hv c hc g
    exact adjacentSwapTwistedRestriction_mul_adelicAt B j h rfl rfl s₀ l v
      (hφ.1 v hv) c hc g
  · intro κ
    change normalizedLeviSlice P (ψ φ l.val) κ.val ∈ _
    rw [normalizedLeviSlice_twistedRestriction, dualRealization_dualRealization]
    exact adjacentSwapLeviPullback_mem_span hm j h
      (V := fun i => {x : (T i).Space // RankinSelbergGlobal.IsSphericalOutside F (T i) S x})
      (fun i x => ContinuousRationalFunctions.evaluate F (m i + 1)
        ((T i).realization.toContinuous x.val))
      (hφ.2 (adjacentSwapCompactArgument hm j h κ l))

end Langlands.Global.GeneralLinearIntertwiningLevi
