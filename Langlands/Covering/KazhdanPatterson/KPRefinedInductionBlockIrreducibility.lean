import Langlands.Covering.KazhdanPatterson.KPBlockJacquetPowerComparison
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionConstituents
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPInductionSocleTransfer
import Langlands.Representation.Aubert.General.JacquetMultiplicityIrreducibility
import Langlands.Representation.FiniteQuotientSemisimplicity
import Langlands.Representation.Tensor.ExternalSubrepresentation
import Langlands.Representation.Tensor.ExternalSubquotient

/-! # Irreducible relative induction and its block factors -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Representation
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open Clifford (piRepresentation)
open scoped commutatorElement

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : Geometric.BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf (Subgroup.pi Set.univ Mᵢ)

variable (hn : (n : F) ≠ 0)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1) (hm₀ : ∀ g, m₀.cochain g = 1)
  (τS : ∀ i : Fin B.length,
    KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε (S i))
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "φQ" => fineLeviPowerMap B S K H c m hB
local notation "ρS" =>
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  (FiniteTensor.external fun i => (τS i).obj.representation).comp
    (FiniteTensor.productSubgroupCoordinates Mᵢ)
local notation "IS" => fun i => (kpNormalizedInduction ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (τS i)

local notation "N" => coveredLeviPowerSubgroup B n σ
local notation "N̂" => blockCoverPowerSubgroup B n κ H c
local notation "Ẑ" => Subgroup.pi Set.univ fun i => Subgroup.center ((G) (B.size i)).Extension
local notation "Zf" => coveredLeviAmbientCenter C σ
local notation "Zc" => coveredLeviAmbientCenter B σ
local notation "R" => fun A => (refinedCoveredInductionFunctor B S σ (D r) hn).obj A

/-- Each given genuine representation on a refined block has irreducible
normalized induction to the cover of that block. -/
def HasIrreducibleNormalizedBlockInductions : Prop :=
  ∀ i, letI := (D (B.size i)).topology; ((IS) i).obj.IsIrreducible

include hm hmᵢ hm₀ in
set_option maxHeartbeats 2400000 in
/-- If the relative normalized induction of the genuine fine Levi tensor is irreducible,
then every normalized block induction of the prescribed genuine block tensors is irreducible.
The comparison assumes the torus law, cochain-one maps and compatibility on the power tuples. -/
theorem isIrreducible_blockInduction_of_refinedInduction (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB)
    (hcompat : RefinedPowerCentralCompatible B S K H c m hB ε D τS ω)
    (hR : letI := (D r).topology; ((R) τB.obj).IsIrreducible) :
    HasIrreducibleNormalizedBlockInductions B S K H c hn D ε τS := by
  unfold HasIrreducibleNormalizedBlockInductions
  classical
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let ρf := τB.obj.representation
  let ρc := ((R) τB.obj).representation
  let ρi := fun i => ((IS) i).obj.representation
  let ρP := FiniteTensor.external fun i => (ρi i).comp (powerFactorPreimage B n κ H c i).subtype
  let q := coarsePowerQuotient B σ (D r) hn κ H c m hB
  let ρN : Representation ℂ (N) ((R) τB.obj) := ρc.comp (N).subtype
  let ρq : Representation ℂ (∀ i, powerFactorPreimage B n κ H c i) ((R) τB.obj) := ρN.comp q
  let d := (Zf ⊔ (φQ).range).index
  obtain ⟨k, ⟨e⟩⟩ := exists_piRepresentation_equiv_metaplecticTensor_comp B S K H c m hB hn ε D
    mᵢ m₀ hS hC hm hmᵢ hm₀ τS α hr hG hskew hrad ωS hτS hα ω τB hτB hcompat
  have hk := pos_of_piEquiv_refinedExternal B S K H c hn D ε m hB mᵢ m₀ hS hC hm hmᵢ hm₀ τS
    (fun i => (hτS i).1) τB k e
  obtain ⟨e₂⟩ := refinedInduction_piEquiv_blockInduction_of_piEquiv B S K H c hn D ε m hB τS τB k e
  change (piRepresentation fun _ : Fin k => ρq).Equiv
    (piRepresentation fun _ : Fin d => ρP) at e₂
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : IsTopologicalGroup (σ).Extension := (D r).isTopologicalGroup
  have : SecondCountableTopology (σ).Extension := localSplit_secondCountableTopology _ (D r)
  have : SecondCountableTopology (leviPreimage C σ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (leviPreimage B σ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : FiniteDimensional ℂ (ρf.IntertwiningMap ρf) :=
    (Clifford.finiteDimensional_finrank_end_le_one ρf fun f =>
      (countableDimensionalSchur ρf
        (Whittaker.MirabolicRigidity.rank_le_aleph0 _ τB.obj.isSmooth hτB.1) hτB.1 f).exists).1
  have : FiniteDimensional ℂ (ρc.IntertwiningMap ρc) :=
    (Clifford.finiteDimensional_finrank_end_le_one ρc fun f =>
      (countableDimensionalSchur ρc
        (Whittaker.MirabolicRigidity.rank_le_aleph0 _ ((R) τB.obj).isSmooth hR) hR f).exists).1
  have : Nontrivial τB.obj :=
    (FiniteIndexRestriction.exists_ne_zero ρf hτB.1).elim fun v hv => ⟨⟨v, 0, hv⟩⟩
  have hωε (a : rootsOfUnity n F) : ω ⟨inl (σ) a, (σ).inl_mem_center a⟩ = ε.val a := by
    obtain ⟨v, hv⟩ := exists_ne (0 : τB.obj)
    apply Units.ext
    apply smul_left_injective ℂ hv
    exact (hτB.2.1 ⟨inl (σ) a, (σ).inl_mem_center a⟩ v).symm.trans (τB.property a v)
  have hpower := coveredLeviPowerSubgroup_le_range_fineLeviPowerMap B S K H c m hB mᵢ m₀
    hS hC hm hmᵢ hm₀
  have hcommf (x y : leviPreimage C σ) : x * y * x⁻¹ * y⁻¹ ∈ (φQ).range :=
    hpower (commutatorElement_mem_coveredLeviPowerSubgroup C n σ x y)
  have : (φQ).range.Normal := CommutatorTwistModel.normal_of_commutator_mem _ hcommf
  have : (Zf ⊔ (φQ).range).Normal := Subgroup.sup_normal _ _
  have : (Zf ⊔ (φQ).range).FiniteIndex :=
    finiteIndex_sup_range_fineLeviPowerMap B S K H c m hB hn mᵢ m₀ hS hC hm hmᵢ hm₀
  have hdf := Clifford.finiteDimensional_finrank_restriction_end_eq_index (φQ).range ρf Zf
    hcommf (coveredLeviCenterCharacter C σ ω)
    (fun z v => hτB.2.1 (coveredLeviAmbientCenterEquiv C σ z) v)
    (nonempty_equiv_twist_fineLevi_of_center B S K H c m hB ω hn ε m₀ hG hskew hrad
      hpower hr hωε ρf (fun z v => hτB.2.1 (coveredLeviAmbientCenterEquiv C σ z) v))
    (Clifford.finrank_intertwiningMap_self_of_isIrreducible hτB.1)
  let ef := Clifford.compIntertwiningMapEquivOfSurjective (φQ).rangeRestrict
    (φQ).rangeRestrict_surjective (ρf.comp (φQ).range.subtype) (ρf.comp (φQ).range.subtype)
  have hdf' : Module.finrank ℂ (IntertwiningMap (ρf.comp (φQ)) (ρf.comp (φQ))) = d :=
    ef.finrank_eq.trans hdf.2
  have : (N).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex B n σ hn
  have : (Zc ⊔ N).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have hdc := Clifford.finiteDimensional_finrank_restriction_end_eq_index N ρc Zc
    (commutatorElement_mem_coveredLeviPowerSubgroup B n σ) (coveredLeviCenterCharacter B σ ω)
    (refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter B S K H c hn D ω τB.obj hτB.2.1)
    (nonempty_equiv_twist_of_le_ker B K H c hn ε m hr hG hskew hrad ρc
      (genuineSmoothProperty_refinedCoveredInduction K H c hn D ε B S ω τB hτB.2.1 inferInstance))
    (Clifford.finrank_intertwiningMap_self_of_isIrreducible hR)
  have hq := coarsePowerQuotient_surjective B σ (D r) hn κ H c m hB
  let ec : IntertwiningMap ρq ρq ≃ₗ[ℂ] IntertwiningMap ρN ρN :=
    Clifford.compIntertwiningMapEquivOfSurjective q hq ρN ρN
  have : FiniteDimensional ℂ (IntertwiningMap ρN ρN) := hdc.1
  have : FiniteDimensional ℂ (IntertwiningMap ρq ρq) := LinearEquiv.finiteDimensional ec.symm
  have hdc' : Module.finrank ℂ (IntertwiningMap ρq ρq) = d :=
    ec.finrank_eq.trans (hdc.2.trans (index_sup_range_fineLeviPowerMap_eq B S K H c m hB).symm)
  have hd : 0 < d := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hb := finiteDimensional_finrank_end_refinedExternal_eq B S K H c hn ε D mᵢ τS hG hskew hrad
    (fun i => (hτS i).1) ωS (fun i => (hτS i).2.1)
  have : FiniteDimensional ℂ (IntertwiningMap ((ρS).comp (Q).subtype) ((ρS).comp (Q).subtype)) :=
    hb.1
  have hfine := (Clifford.finiteDimensional_finrank_end_of_piEquiv hk e).2
  have hblock := Clifford.finiteDimensional_finrank_end_of_piEquiv hd e₂.symm
  have : FiniteDimensional ℂ (ρP.IntertwiningMap ρP) := hblock.1
  rw [hdf'] at hfine
  have heq : Module.finrank ℂ (ρP.IntertwiningMap ρP) =
      (((Ẑ).subgroupOf (Subgroup.pi Set.univ Mᵢ)) ⊔ Q).index := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hd)
    exact hblock.2.trans ((congrArg (fun x => k * k * x) hdc').trans
      (hfine.trans (congrArg (fun x => d * d * x) hb.2)))
  let A := FiniteTensor.externalSmoothObject (fun i => ((IS) i).obj)
  let ρA := A.representation
  let f := blockCoverPowerCoordinates B n κ H c
  have hcomp : ρA.comp (N̂).subtype = ρP.comp f.toMonoidHom := rfl
  let eA : IntertwiningMap (ρA.comp (N̂).subtype) (ρA.comp (N̂).subtype) ≃ₗ[ℂ]
      IntertwiningMap ρP ρP :=
    Clifford.compIntertwiningMapEquivOfSurjective f.toMonoidHom f.surjective ρP ρP
  have hPdim : Module.finrank ℂ (IntertwiningMap (ρA.comp (N̂).subtype) (ρA.comp (N̂).subtype)) =
      ((Ẑ) ⊔ N̂).index :=
    eA.finrank_eq.trans (heq.trans (index_sup_blockCoverPowerSubgroup_eq B S K H c))
  have : FiniteDimensional ℂ
      (IntertwiningMap (ρA.comp (N̂).subtype) (ρA.comp (N̂).subtype)) :=
    LinearEquiv.finiteDimensional eA.symm
  have : (N̂).FiniteIndex := blockCoverPowerSubgroup_finiteIndex B n κ H c hn
  have : ((Ẑ) ⊔ N̂).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have hcomm := commutator_mem_blockCoverPowerSubgroup B K H c
  have : ((Ẑ) ⊔ N̂).Normal :=
    CommutatorTwistModel.normal_of_commutator_mem _ fun x y => Subgroup.mem_sup_right (hcomm x y)
  let ωA : (Ẑ) →* ℂˣ := (BaseChange.piProductCharacter ωS).comp (FiniteTensor.productSubgroupCoordinates _)
  have hIω (i : Fin B.length) := kpNormalizedInduction_hasCentralCharacter
    ((G) (B.size i)) (D (B.size i)) hn ε (S i) (ωS i) (τS i) (hτS i).2.1
  have hωA (z : Ẑ) (v : A) : ρA z v = (ωA z : ℂ) • v := by
    change FiniteTensor.external ρi z.val v = _
    rw [external_apply_eq_prod_smul ρi z.val
      (fun i => (ωS i ⟨z.val i, z.property i (Set.mem_univ i)⟩ : ℂ))
      (fun i w => hIω i ⟨z.val i, z.property i (Set.mem_univ i)⟩ w) v]
    simp [ωA, BaseChange.piProductCharacter_apply, FiniteTensor.productSubgroupCoordinates]
    rfl
  obtain ⟨eEnd⟩ := Clifford.nonempty_restriction_intertwiningMap_equiv (N̂) ρA ρA (Ẑ) hcomm
    ωA hωA hωA (nonempty_equiv_twist_blockExternal K H c B hn ε D hG hskew hrad (IS))
  have hIndex : 0 < ((Ẑ) ⊔ N̂).index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : FiniteDimensional ℂ (Fin ((Ẑ) ⊔ N̂).index → ρA.IntertwiningMap ρA) :=
    LinearEquiv.finiteDimensional eEnd
  let proj : (Fin ((Ẑ) ⊔ N̂).index → ρA.IntertwiningMap ρA) →ₗ[ℂ] ρA.IntertwiningMap ρA :=
    LinearMap.proj ⟨0, hIndex⟩
  have : FiniteDimensional ℂ (ρA.IntertwiningMap ρA) :=
    Module.Finite.of_surjective proj (fun x => ⟨fun _ => x, rfl⟩)
  have hone : Module.finrank ℂ (ρA.IntertwiningMap ρA) = 1 := by
    have hdim := eEnd.finrank_eq
    rw [hPdim, Module.finrank_pi_fintype] at hdim
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdim
    exact Nat.eq_of_mul_eq_mul_left hIndex (hdim.symm.trans (mul_one _).symm)
  have hsemN : IsSemisimpleRepresentation ρN :=
    FiniteIndexRestriction.isSemisimpleRepresentation_comp ρc N hR
  have hsemq := (Clifford.isSemisimpleRepresentation_comp_iff q hq ρN).mpr hsemN
  have hsem := Clifford.isSemisimpleRepresentation_piRepresentation (fun _ : Fin k => hsemq)
  let p := (Clifford.piProj (fun _ : Fin d => ρP) ⟨0, hd⟩).comp e₂.toIntertwiningMap
  have hp : Function.Surjective p := fun x => ⟨e₂.symm (fun _ => x), by simp [p, Clifford.piProj]⟩
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hsem
  have hsemP : ρP.IsSemisimpleRepresentation :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
      (IsSemisimpleModule.of_surjective (IntertwiningMap.equivLinearMapAsModule _ _ p) hp)
  have hsemA : IsSemisimpleRepresentation (ρA.comp (N̂).subtype) := by
    rw [hcomp]
    exact (Clifford.isSemisimpleRepresentation_comp_iff f.toMonoidHom f.surjective ρP).mpr hsemP
  let : Fintype ((∀ i : Fin B.length, ((G) (B.size i)).Extension) ⧸ N̂) := Fintype.ofFinite _
  let : Invertible (Fintype.card ((∀ i : Fin B.length, ((G) (B.size i)).Extension) ⧸ N̂) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsemFull := FiniteQuotientAveraging.isSemisimpleRepresentation_of_normalRestriction ρA (N̂) hsemA
  have hne (i : Fin B.length) : Nontrivial ((IS) i).obj := by
    have : Nontrivial (τS i).obj :=
      (FiniteIndexRestriction.exists_ne_zero (τS i).obj.representation (hτS i).1).elim
        fun v hv => ⟨⟨v, 0, hv⟩⟩
    exact kpNormalizedInduction_nontrivial ((G) (B.size i)) (D (B.size i)) hn ε (S i)
      (B.positive i) (τS i)
  have : Nontrivial A := FiniteTensor.nontrivial_piTensorProduct hne
  have hRank : Module.rank ℂ (ρA.IntertwiningMap ρA) ≤ 1 := by
    rw [← Module.finrank_eq_rank, hone]
    simp
  have hAirr : ρA.IsIrreducible :=
    Aubert.General.isIrreducible_of_semisimple_rank_endomorphism_le_one A hsemFull hRank
  intro i
  have := hne i
  change (ρi i).IsIrreducible
  have : Nontrivial (Subrepresentation (ρi i)) :=
    ⟨⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule ℂ ((IS) i).obj) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩⟩
  refine ⟨fun U => ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · right
    by_contra ht
    have hne' (j : ({i}ᶜ : Set (Fin B.length))) := hne j
    rcases hAirr.eq_bot_or_eq_top (FiniteTensor.externalSlotSubrepresentation ρi i U) with hb | ht'
    · exact FiniteTensor.externalSlotSubrepresentation_ne_bot ρi i hne' U hU hb
    · exact FiniteTensor.externalSlotSubrepresentation_ne_top ρi i hne' U ht ht'

end Langlands.KazhdanPatterson
