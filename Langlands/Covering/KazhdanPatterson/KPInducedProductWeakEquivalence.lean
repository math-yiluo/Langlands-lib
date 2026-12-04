import Langlands.Covering.KazhdanPatterson.KPMultisegmentCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDeterminantTwist
import Langlands.Covering.KazhdanPatterson.KPTensorExistence
import Langlands.Covering.KazhdanPatterson.KPTensorUniqueness
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison

/-! # Weak equivalence of products on a fixed covered Levi -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) {r : ℕ} (B : BlockShape r)

local notation "σ" => (CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c))
local notation "κ" => (fun i => K (BlockShape.size B i))
local notation "Char" => (Subgroup.center (NormalizedTwoCocycle.Extension σ) →* ℂˣ)
local notation "Comparison" => (NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c)
  σ (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))

variable (hB : 0 < B.length)

local notation "IsTensor[" m "]" => (IsGenuineMetaplecticTensorProduct B n σ hn
  (D r) ε κ H c m hA (fun i => D (BlockShape.size B i)) hB)
local notation "Ind" => (kpNormalizedInduction σ (D r) hn ε B)

/-- Two families of genuine representations of the block covers of the shape `B` are
weakly equivalent position by position. -/
def KPBlockwiseWeaklyEquivalent (π π' : ∀ i : Fin B.length,
    KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε) : Prop :=
  ∀ i, letI := (D (B.size i)).topology
    IsKPWeaklyEquivalent (inl ((K (B.size i)).pointwiseMul (determinantTwist H c)))
      (projection ((K (B.size i)).pointwiseMul (determinantTwist H c)))
      (D (B.size i)).continuous_projection
      (projection_inl ((K (B.size i)).pointwiseMul (determinantTwist H c))) n hn ε (π i) (π' i)

variable {π π' : ∀ i : Fin B.length,
    KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε}
  (hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε B π π')
  (hirr : ∀ i, letI := (D (B.size i)).topology; (π' i).obj.IsIrreducible)
  (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
  (htorus : ∀ s (t v : Fin s → Fˣ),
    (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
      torusPairing H c t v)

omit [NeZero n] in
include hweak in
private theorem tensor_change (m m' : Comparison) (ω : Char)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε B)
    (hτ : IsTensor[m] π ω τ) : IsTensor[m'] π' ω τ := by
  have ht := IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences B n σ hn
    (D r) ε κ H c m hA (fun i => D (B.size i)) hB hweak hτ
  exact (isGenuineMetaplecticTensorProduct_iff_of_comparison B n σ hn
    (D r) ε κ H c m m' hA (fun i => D (B.size i)) hB π' ω τ).mp ht

include hweak hirr hr hskew hrad htorus in
/-- Weakly equivalent irreducible factors on a fixed shape give isomorphic
normalized products at the same ambient central character. -/
theorem kpInduced_iso_of_weakBlockEquivalence (m m' : Comparison) (ω : Char)
    (τ τ' : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε B)
    (hτ : IsTensor[m] π ω τ) (hτ' : IsTensor[m'] π' ω τ') :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    Nonempty ((Ind).obj τ ≅ (Ind).obj τ') := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  have ht := tensor_change hn hA K H c D ε B hB hweak m m' ω τ hτ
  obtain ⟨i⟩ := nonempty_iso_of_isGenuineMetaplecticTensorProduct B n σ hn
    (D r) ε κ H c m' hA (fun i => D (B.size i)) hB π' hr (htorus _) (fun i => htorus _)
    hskew hrad hirr ω τ τ' ht hτ'
  exact ⟨(Ind).mapIso i⟩

include hirr in
/-- Two ambient central characters realized by the same irreducible block family agree on
the intersection of the ambient centre with the determinant-power Levi preimage. -/
private theorem smallCenter_agreement (m : Comparison) (ω ω' : Char)
    (τ τ' : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε B)
    (hτ : IsTensor[m] π' ω τ) (hτ' : IsTensor[m] π' ω' τ') :
    ∀ z : Subgroup.center (NormalizedTwoCocycle.Extension σ),
      z.val ∈ powerLeviPreimage B n σ → ω z = ω' z := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  let T := coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA
    (fun i => D (B.size i)) hB π'
  let : Nontrivial T.obj := coveredLeviBlockPowerTensor_nontrivial B n σ hn
    (D r) ε κ H c m hA (fun i => D (B.size i)) hB π' hirr
  have hC := centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct B n σ hn
    (D r) ε κ H c m hA (fun i => D (B.size i)) hB π' hirr ω τ hτ
  have hC' := centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct B n σ hn
    (D r) ε κ H c m hA (fun i => D (B.size i)) hB π' hirr ω' τ' hτ'
  let e := coveredLeviAmbientCenterEquiv B σ
  intro z hz
  obtain ⟨v, hv⟩ := exists_ne (0 : T.obj)
  let w := e.symm z
  have hw : w.val ∈ coveredLeviPowerSubgroup B n σ :=
    (mem_coveredLeviPowerSubgroup_iff B n σ w.val).mpr hz
  apply Units.ext
  apply smul_left_injective ℂ hv
  have h := (hC w hw v).symm.trans (hC' w hw v)
  change (ω (e (e.symm z)) : ℂ) • v = (ω' (e (e.symm z)) : ℂ) • v at h
  simpa only [MulEquiv.apply_symm_apply] using h

include hweak hirr hr hskew hrad htorus in
/-- Weakly equivalent irreducible block families on a fixed shape give weakly
equivalent normalized products at any pair of realized central characters. -/
theorem kpInduced_weaklyEquivalent_of_weakBlockEquivalence
    (m m' : Comparison) (ω ω' : Char)
    (τ τ' : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε B)
    (hτ : IsTensor[m] π ω τ) (hτ' : IsTensor[m'] π' ω' τ') :
    letI : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
    IsKPWeaklyEquivalent (inl σ) (projection σ) (D r).continuous_projection
      (projection_inl σ) n hn ε ((Ind).obj τ) ((Ind).obj τ') := by
  let : TopologicalSpace (NormalizedTwoCocycle.Extension σ) := (D r).topology
  have ht := tensor_change hn hA K H c D ε B hB hweak m m' ω τ hτ
  obtain ⟨χ, hχ, hω⟩ := exists_kpDeterminantTwist_of_smallCenter_agreement
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) B hr
    (htorus _) hskew hrad ω ω'
    (smallCenter_agreement hn hA K H c D ε B hB hirr m' ω ω' τ τ' ht hτ')
  obtain ⟨τχ, hτχ, ⟨i⟩⟩ := kpDeterminantTwist_induced_product χ hχ hB π' m' ω
    ((Ind).obj τ) τ ht ⟨Iso.refl _⟩
  rw [hω] at hτχ
  obtain ⟨j⟩ := nonempty_iso_of_isGenuineMetaplecticTensorProduct B n σ hn
    (D r) ε κ H c m' hA (fun i => D (B.size i)) hB π' hr (htorus _) (fun i => htorus _)
    hskew hrad hirr ω' τχ τ' hτχ hτ'
  exact ⟨χ, hχ, ⟨i ≪≫ (Ind).mapIso j⟩⟩

end Langlands.KazhdanPatterson
