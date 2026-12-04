import Langlands.Covering.KazhdanPatterson.EqualBlockPowerTensorCoefficients
import Langlands.Representation.Induction.JacquetSummandDetection

/-! # A realized equal-factor product with a non-scalar Jacquet action -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Shahidi ClosedSemidirect
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear ((r + 1) + (r + 1)) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (κ : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "hr" => (Nat.succ_pos r)
local notation "B" => (twoBlocks (r + 1) (r + 1) hr hr)
local notation "L" => (leviPreimage B σ)
local notation "κs" => (fun i : Fin 2 => κ (BlockShape.size B i))
local notation "η" => (CentralTwoCocycle.pointwiseMul (κ (r + 1)) (determinantTwist H c))

variable (m : NormalizedTwoCocycle.MapData
  (blockLeviCocycle (twoBlocks (r + 1) (r + 1) (Nat.succ_pos r) (Nat.succ_pos r))
    (fun i : Fin 2 => κ (BlockShape.size (twoBlocks (r + 1) (r + 1) (Nat.succ_pos r) (Nat.succ_pos r)) i)) H c)
  σ (MonoidHom.id (rootsOfUnity n F)) (BlockShape.leviEmbedding (twoBlocks (r + 1) (r + 1) (Nat.succ_pos r) (Nat.succ_pos r)) F))
  (D₀ : ∀ s, LocalSplitData (projection ((κ s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (π : letI : TopologicalSpace ((κ (r + 1)).pointwiseMul (determinantTwist H c)).Extension :=
      (D₀ (r + 1)).topology;
    GenuineSmoothRep.{u, u, u} (inl ((κ (r + 1)).pointwiseMul (determinantTwist H c))) ε)

local notation "Dᵢ" => (fun i : Fin 2 => D₀ (BlockShape.size B i))
set_option quotPrecheck false in
set_option hygiene false in
local notation "πᵢ" => (twoBlocksFamily (T := fun s =>
  letI : TopologicalSpace (CentralTwoCocycle.pointwiseMul (κ s) (determinantTwist H c)).Extension :=
    (D₀ s).topology
  GenuineSmoothRep.{u, u, u} (inl (CentralTwoCocycle.pointwiseMul (κ s) (determinantTwist H c))) ε)
    hr hr π π)
local notation "IsProduct" =>
  (IsGenuineMetaplecticTensorProduct B n σ hn D ε κs H c m hA Dᵢ Nat.zero_lt_two πᵢ)
local notation "T" => (kpParabolicTriple σ D hn B)

set_option maxHeartbeats 4000000 in
/-- Some admissible unitary realization of two equal admissible unitary factors
has a central Levi element whose scalar action on the datum becomes non-scalar
on the normalized upper Jacquet module of its induction. -/
theorem exists_kpEqualBlockProduct_nonscalarJacquet
    {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (hπa : letI : TopologicalSpace (η).Extension := (D₀ (r + 1)).topology; π.obj.IsAdmissible)
    (hπi : letI : TopologicalSpace (η).Extension := (D₀ (r + 1)).topology; π.obj.IsIrreducible)
    (b : letI : TopologicalSpace (η).Extension := (D₀ (r + 1)).topology;
      InvariantPositiveForm π.obj.representation) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear ((r + 1) + (r + 1)) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear ((r + 1) + (r + 1)) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∃ (ω : Subgroup.center σ.Extension →* ℂˣ)
      (τ : GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε),
      IsProduct ω τ ∧ τ.obj.IsAdmissible ∧ IsUnitarizable τ.obj.representation ∧
      ∃ (z : Subgroup.center L) (c₀ : ℂ),
        (∀ v : τ.obj, τ.obj.representation z.val v = c₀ • v) ∧
        let θ := trivialRadicalCharacter T
        let J := θ.normalizedLocalizationFunctor.obj (θ.normalizedInductionFunctor.obj τ.obj)
        ∃ q : J, J.representation z.val q ≠ c₀ • q := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear ((r + 1) + (r + 1)) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F _
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup (GeneralLinear ((r + 1) + (r + 1)) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F _
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have hM : IsClosed (L : Set σ.Extension) :=
    ((B).isClosed_leviSubgroup F).preimage D.continuous_projection
  have : LocallyCompactSpace L := hM.locallyCompactSpace
  have : NonarchimedeanGroup L := subgroupNonarchimedean _
  let X := coveredLeviBlockPowerTensor B n σ hn D ε κs H c m hA Dᵢ Nat.zero_lt_two πᵢ
  let C := coveredLeviPowerCoinduction B n σ hn D ε X
  obtain ⟨hXa, hXu⟩ := coveredLeviBlockPowerTensor_admissible_and_isUnitarizable
    B n σ hn D ε κs H c m hA Dᵢ Nat.zero_lt_two πᵢ
    (fun i => by fin_cases i <;> exact hπa) (fun i => by fin_cases i <;> exact ⟨b⟩)
  obtain ⟨hCa, hCu⟩ := coveredLeviPowerCoinduction_admissible_and_isUnitarizable B n σ hn D ε X hXa hXu
  have hcof (K : OpenSubgroup L) : ∃ J : OpenSubgroup L, IsCompact (J : Set L) ∧ J ≤ K := by
    obtain ⟨J, hJ, hJK⟩ := compactOpenSubgroupBasis L (K : Set L) K.mem_nhds_one
    exact ⟨J, hJ, fun _ hx => hJK hx⟩
  have hsem := admissibleUnitarySemisimplicity L hcof C.obj C.obj.representation hCa hCu
  obtain ⟨z, c₀, v, f, hz, hf, hq⟩ := exists_kpPowerCoinduction_centralDifference
    σ D hn hA κ H c m D₀ ε π hϖ hπa hπi b
  let θ := trivialRadicalCharacter T
  obtain ⟨U, hUi, ⟨i, hi⟩, ⟨p, hp⟩, hnon⟩ :=
    θ.exists_irreducible_summand_of_nonscalar_localization C.obj hsem z.val c₀ v f hf hq
  let τ : GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε :=
    ⟨U, GenuineSmoothRep.property_of_injective _ _ i hi C.property⟩
  have hτa : τ.obj.IsAdmissible := isAdmissible_of_injective (SmoothRep.hom i) hi hCa
  have hτu : IsUnitarizable τ.obj.representation := hCu.of_injective (SmoothRep.hom i) hi
  obtain ⟨ω, hω⟩ := IsGenuineMetaplecticTensorProduct.of_powerCoinduction_quotient
    B n σ hn D ε κs H c m hA Dᵢ Nat.zero_lt_two πᵢ τ hτa hUi p hp
  refine ⟨ω, τ, hω, hτa, hτu, z, c₀, ?_, hnon⟩
  intro x
  apply hi
  have h₁ := (SmoothRep.hom i).isIntertwining _ _ z.val x
  have h₂ := hz (SmoothRep.hom i x)
  exact h₁.trans (h₂.trans (map_smul (SmoothRep.hom i) c₀ x).symm)

end Langlands.KazhdanPatterson
