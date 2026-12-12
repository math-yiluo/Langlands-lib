import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussInducingLevels

/-!
# Inducing data for the rank-two Gauss sum series

The Gauss character determines a quasicharacter on the covered power torus. Deep
Kubota levels allow it to extend to the Whittaker inducing torus of §II.3.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain KTheory Langlands.Global WeilHilbertSymbol
open Langlands.Covering.GenuineAutomorphic
open GeneralLinear (transvectionUnit permutation)
open NormalizedTwoCocycle.Extension (projection)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The levels and inducing quasicharacters for the specified Gauss data. The exponent and
root character are those of the quasicharacter on the covered power torus. -/
structure KPRankTwoGaussWhittakerInduction (S : Finset (FinitePlace K))
    (ψ : AddChar (Adeles K) Circle) (X : K) (ε : rootsOfUnity n K →* ℂˣ)
    (u : ∀ v : FinitePlace K, Multiplicative (F (.inl v)) →* ((D).localCocycle (.inl v)).Extension)
    (w : ∀ v : FinitePlace K, ((D).localCocycle (.inl v)).Extension)
    (χ : HeckeCharacter K) (σ : ℝ) where
  depth : FinitePlace K → ℕ
  depth_pos : ∀ v, 0 < depth v
  argument : IsKPRankTwoGaussArgument ψ (kpRankTwoGaussLevelIdeal S depth) X
  levels : KPRankTwoWhittakerLevels D S
  idealAt_eq : ∀ v, levels.idealAt v = kpRankTwoGaussLocalIdeal v.val (depth v.val)
  principalUnitPower : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)),
    x ∈ levels.idealAt v → ∃ a : F (.inl v.val), a ^ n = 1 + (x : F (.inl v.val))
  kubota : IsKPRankTwoKubotaLevel D levels u w
  omega : kpPowerCenterPreimage D 0 →* ℂˣ
  isWhittakerCharacter : letI := C.localTopology
    IsKPRankTwoWhittakerCharacter D levels C.rationalLift ε omega
  omegaStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ
  isExtension : letI := C.localTopology
    IsKPRankTwoWhittakerExtension D levels C.rationalLift omega omegaStar
  exponent : IsKPEisensteinExponent D 0 omega ![σ - 1, 0]
  rootCharacter : IsKPRootPowerHeckeCharacter D 0 omega 0 1 (kpGaussRootCharacter n χ)

namespace KPRankTwoGaussWhittakerInduction

variable {C} {ψ : AddChar (Adeles K) Circle} {X : K} {ε : rootsOfUnity n K →* ℂˣ}
  {u : ∀ v : FinitePlace K, Multiplicative (KTheory.placeCompletion K (.inl v)) →*
    (C.datum.localCocycle (.inl v)).Extension}
  {w : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension}
  {χ : HeckeCharacter K} {σ : ℝ} (I : KPRankTwoGaussWhittakerInduction C S ψ X ε u w χ σ)

/-- The product of prime powers whose localizations give the inducing levels at `S`. -/
def levelIdeal : Ideal (𝓞 K) := kpRankTwoGaussLevelIdeal S I.depth

theorem levelIdeal_ne_bot : I.levelIdeal ≠ ⊥ :=
  kpRankTwoGaussLevelIdeal_ne_bot S I.depth

theorem mem_iff_levelIdeal_le (v : FinitePlace K) : v ∈ S ↔ I.levelIdeal ≤ v.asIdeal :=
  mem_iff_kpRankTwoGaussLevelIdeal_le (fun v _ => I.depth_pos v) v

theorem mem_idealAt_iff (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)) :
    x ∈ I.levels.idealAt v ↔ ∃ a ∈ I.levelIdeal, ∃ z : O (.inl v.val),
      (x : F (.inl v.val)) = algebraMap K (F (.inl v.val)) ((a : 𝓞 K) : K) * z := by
  rw [I.idealAt_eq v]
  exact mem_kpRankTwoGaussLocalIdeal_iff I.depth v.property x

end KPRankTwoGaussWhittakerInduction

private theorem whittakerPowerLevel_of_principalUnits (L : KPRankTwoWhittakerLevels D S)
    (hpow : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)),
      x ∈ L.idealAt v → ∃ a : F (.inl v.val), a ^ n = 1 + (x : F (.inl v.val))) :
    IsKPRankTwoWhittakerPowerLevel D S L := by
  intro v t ht i
  obtain ⟨x, hx, he⟩ :=
    ((Conductor.mem_principalCongruenceSubgroup_iff (O (.inl v.val)) 1 (L.idealAt v) _).mp ht).1 i i
  rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq] at he
  obtain ⟨a, ha⟩ := hpow v x hx
  have heq : a ^ n = (t i : F (.inl v.val)) := by
    rw [ha, he]
    ring
  have hne : a ≠ 0 := by
    rintro rfl
    exact (Units.ne_zero (t i)) (by simpa only [zero_pow (NeZero.ne n)] using heq.symm)
  refine ⟨Units.mk0 a hne, Units.ext ?_⟩
  simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using heq

namespace KPRankTwoAdelicCoverData

/-- A Gauss series character with Hecke extension admits Whittaker inducing data on the
adelic rank-two cover at `c = 0`. -/
theorem nonempty_gaussWhittakerInduction [NumberField.IsTotallyComplex K]
    [IsPrincipalIdealRing R[S]]
    (htame : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : R[S])
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    (u : ∀ v : FinitePlace K, Multiplicative (F (.inl v)) →* ((D).localCocycle (.inl v)).Extension)
    (w : ∀ v : FinitePlace K, ((D).localCocycle (.inl v)).Extension)
    (hu : ∀ (v : FinitePlace K) (x : F (.inl v)),
      projection ((D).localCocycle (.inl v)) (u v (Multiplicative.ofAdd x)) =
        transvectionUnit 0 1 (by decide) x)
    (hw : ∀ v : FinitePlace K, projection ((D).localCocycle (.inl v)) (w v) =
      permutation 2 (F (.inl v)) Fin.revPerm)
    {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K} (hχ : φ.IsHeckeExtension χ)
    {σ : ℝ} (hσ : φ.HasAbsoluteExponent σ) :
    Nonempty (KPRankTwoGaussWhittakerInduction C S ψ (X : K) ε u w χ σ) := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  obtain ⟨κ, hκ, hκunit, hκtriv⟩ := C.exists_gaussUnitaryGenuineCharacter S htame ε
  let ω := kpRankTwoGaussInducingCharacter D hχ κ
  have hω : IsKPEisensteinCharacter D 0 C.rationalLift ε ω :=
    kpRankTwoGaussInducingCharacter_isKPEisensteinCharacter D C.isOpen_liftedLevel
      C.isLocalHomeomorph_projection C.projection_rationalLift hκ hχ
  obtain ⟨m, hm⟩ := C.exists_trivialOnGaussInducingLevels_depth hχ
    (fun z hz => hκtriv z (Or.inr hz)) hω.1
  obtain ⟨e, he, hX, L, hI, hpow, hKubota⟩ :=
    C.exists_kpRankTwoGaussKubotaLevel htame hψ X u w hu hw m
  have hωL : IsKPRankTwoWhittakerCharacter D L C.rationalLift ε ω :=
    ⟨hε, hω, hm L hKubota (fun v => ⟨e v.val, (he v.val).1, hI v⟩)⟩
  have hExtension : KPRankTwoWhittakerExtensionAt D C.rationalLift :=
    kpRankTwoWhittakerExtension K n hζ C.hc C.ρ C.J C.hJ C.split C.split_right
      C.hcoeff torusQuotientProjection_injective
  obtain ⟨ωStar, hωStar⟩ := hExtension C.isOpen_liftedLevel C.isLocalHomeomorph_projection
    S inferInstance L (whittakerPowerLevel_of_principalUnits C L hpow) ε ω hωL
  refine ⟨⟨e, fun v => (he v).2, hX, L, hI, hpow, hKubota, ω, hωL, ωStar, hωStar, ?_, ?_⟩⟩
  · exact kpRankTwoGaussInducingCharacter_exponent D hκunit hχ hσ
  · apply C.gaussInducingCharacter_rootCharacter hχ
    intro x
    apply hκtriv
    left
    exact kpAdelicCorootLift_pow_mem_kpPowerBoxProduct C.hc C.ρ C.hJ C.split C.split_right
      C.hcoeff (by decide : (0 : Fin 2) ≠ 1) x

end KPRankTwoAdelicCoverData

end Langlands.KazhdanPatterson
