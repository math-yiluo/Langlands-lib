import Langlands.BaseChange.StandardIwahoriBlockFactorization
import Langlands.BaseChange.KappaIwahoriConstantTerm
import Langlands.BaseChange.NormalizedParabolicConstantTermUnit
import Langlands.AllField.Group.GL.BlockContractionProof
import Langlands.AllField.Representation.Jacquet.Parabolic
import Langlands.Representation.Jacquet.IwahoriJacquetNonvanishing

/-! # Iwahori fixed vectors in the normalized Jacquet module -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet Correspondence GeneralLinear TwistedVanDijk ValuativeRel
open AllField.GeneralLinear

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : GeneralLinear.BlockShape (n + 1))
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F) V)

local notation "G" => GeneralLinear (n + 1) F
local notation "S" => GeneralLinear.BlockShape.singletons (n + 1)
local notation "I" => J0 F (blkOf S)
local notation "M" => B.leviSubgroup F
local notation "N" => B.unipotentSubgroup F
local notation "Nbar" => B.oppositeUnipotentSubgroup F
local notation "T" => LocalFieldData.ofInstances F

/-- In the absence of standard Iwahori fixed vectors, the normalized Jacquet module
has no fixed vectors under the standard Iwahori in the Levi. -/
def StandardIwahoriJacquetStatement : Prop :=
  IsSmooth ρ → fixedVectors ρ I = ⊥ →
    fixedVectors (LocalFieldData.normalizedJacquet T B ρ) (standardLeviIwahori F B) = ⊥

set_option maxHeartbeats 850000 in
theorem standardIwahoriJacquet : StandardIwahoriJacquetStatement F B ρ := by
  intro hρ hfix
  let := LocalFieldTopology.t2Space F
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let K : OpenSubgroup G := ⟨I, SubfieldOrbitalDescent.isOpen_J0 hϖ _⟩
  have hK : IsCompact (K : Set G) := SubfieldOrbitalDescent.isCompact_J0 hϖ _
  let hMN : M ≤ Subgroup.normalizer N := B.leviSubgroup_le_normalizer_unipotentSubgroup F
  obtain ⟨a, ha⟩ := AllField.GeneralLinear.BlockShape.deepChamberNonempty B T 1 zero_lt_one
  let c : M := B.blockScalarInLevi F a
  have hcentral (m : M) : Commute c m := by
    obtain ⟨x, rfl⟩ := (B.leviEquiv F).surjective m
    exact (show Commute (B.blockScalarLevi F a) x from
      B.blockScalarLevi_commute F a x).map (B.leviEquiv F).toMonoidHom
  have hlevi (m : G) (hm : m ∈ K.toSubgroup ⊓ M) :
      c.val⁻¹ * m * c.val ∈ K.toSubgroup ⊓ M := by
    have he := congrArg Subtype.val (hcentral ⟨m, hm.2⟩).inv_left.eq
    change c.val⁻¹ * m = m * c.val⁻¹ at he
    rwa [he, inv_mul_cancel_right]
  have hcontract (L : OpenSubgroup G) :
      ∃ s : ℕ, ∀ l ∈ K.toSubgroup ⊓ Nbar, (c.val ^ s)⁻¹ * l * c.val ^ s ∈ L := by
    let C : Set G := (K : Set G) ∩ (Nbar : Set G)
    have hC : IsCompact C := hK.inter_right (B.isClosed_oppositeUnipotentSubgroup F)
    obtain ⟨ε, hε, _, hc⟩ :=
      AllField.GeneralLinear.BlockShape.uniformCompactBlockContraction B T ∅ C
        isCompact_empty (Set.empty_subset _) hC Set.inter_subset_right L L.mem_nhds_one
    obtain ⟨s, hs⟩ :=
      AllField.GeneralLinear.BlockShape.strictPowersEventuallyDeep B T a ha ε hε
    refine ⟨s, fun l hl => ?_⟩
    have hpow : B.blockScalar F (fun i => a i ^ s) = c.val ^ s :=
      map_pow (B.blockScalar F) a s
    rw [← hpow]
    exact (hc (fun i => a i ^ s) (hs s le_rfl)).2 l hl
  apply le_antisymm _ bot_le
  intro y hy
  rw [Submodule.mem_bot]
  by_contra hy₀
  let e := B.jacquetModuleEquiv ρ
  let J := LocalFieldData.normalizedJacquet T B ρ
  have hey : e y ∈ fixedVectors (Jacquet.action ρ N M hMN) (K.toSubgroup.comap (M).subtype) := by
    intro m
    let x := (B.leviEquiv F).symm m.val
    have hx : B.leviEmbedding F x = m.val.val := congrArg Subtype.val
      ((B.leviEquiv F).apply_symm_apply m.val)
    have hxI : x ∈ standardLeviIwahori F B := by
      change B.leviEmbedding F x ∈ I
      rw [hx]
      exact m.property
    have hxK : B.leviEmbedding F x ∈ standardMaximalCompact F (n + 1) := by
      rw [standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup]
      have h := (mem_Kint_iff _).mp (J0_le_Kint _ hxI)
      simpa only [Valuation.mem_integer_iff] using h
    have hxδ : (T).leviHalfModulus B x = 1 :=
      leviHalfModulus_eq_one_of_mem_leviIntegralCompacts F B x (by
        rw [coe_leviIntegralCompacts]
        exact (leviEmbedding_mem_integralGL_iff B x).mp hxK)
    have hxy : J x y = y := hy ⟨x, hxI⟩
    change Jacquet.action ρ N M hMN m.val (e y) = e y
    obtain ⟨v, rfl⟩ := B.jacquetMk_surjective ρ y
    rw [LocalFieldData.normalizedJacquet_mk_eq_inv_halfModulus T B ρ, hxδ, inv_one,
      one_smul] at hxy
    simpa only [e, BlockShape.jacquetModuleEquiv_mk, Jacquet.action_mk, hx] using congrArg e hxy
  have hnonzero : (⟨e y, hey⟩ : fixedVectors (Jacquet.action ρ N M hMN)
      (K.toSubgroup.comap (M).subtype)) ≠ 0 := by
    intro h
    apply hy₀
    exact e.injective (by simpa only [map_zero, ZeroMemClass.coe_zero] using congrArg Subtype.val h)
  have hnontriv := Jacquet.nontrivial_fixedVectors_of_contraction ρ hρ K hK N M Nbar hMN
    (standardIwahoriBlockFactorization F B) c hlevi hcontract ⟨⟨_, 0, hnonzero⟩⟩
  change Nontrivial (fixedVectors ρ I) at hnontriv
  rw [hfix] at hnontriv
  exact not_nontrivial (⊥ : Submodule ℂ V) hnontriv

end Langlands.BaseChange
