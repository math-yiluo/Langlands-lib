import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Covering.KazhdanPatterson.KPRealTwistTransport
import Langlands.Covering.KazhdanPatterson.KPSegmentReverseProductSocle
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductUnitarity
import Langlands.Representation.Classification.BernsteinShiftedHighestDerivativeUnitarityProof
import Langlands.Representation.SemisimpleIntertwining
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof

/-! # Jacquet multiplicity one after a common unitary twist -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPFamilyRep K H c ε D s

/-- At the real determinant exponent `s`, every twisted block factor is
admissible and admits an invariant positive form. -/
def HasAdmissibleUnitaryKPBlockRealTwist {r : ℕ} (B : BlockShape r)
    (π : ∀ i : Fin B.length, 𝓡 (B.size i)) (s : ℝ) : Prop :=
  ∀ i, letI := (D (B.size i)).topology
    let πs := kpBlockRealPowerTwist B ε (fun j => K (B.size j)) H c
      (fun j => D (B.size j)) π (fun _ => s) i
    πs.obj.IsAdmissible ∧ IsUnitarizable πs.obj.representation

set_option maxHeartbeats 600000 in
/-- An induced product with Jacquet multiplicity one is irreducible when a single real
determinant twist makes all its factors admissible and unitarizable. -/
theorem IsKPInducedProduct.isIrreducible_of_jacquetMultiplicityOne_of_unitary_twist
    {r : ℕ} (hr : 0 < r) {B : BlockShape r} {hB : 0 < B.length}
    {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε B hB π ω)
    (s : ℝ) (hunitary : HasAdmissibleUnitaryKPBlockRealTwist
      (K := K) (H := H) (c := c) (D := D) (ε := ε) B π s) :
    letI := (D r).topology; P.obj.IsIrreducible := by
  let σ := 𝒢 r
  let T := D r
  let : TopologicalSpace σ.Extension := T.topology
  let : IsTopologicalGroup σ.Extension := T.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := T.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := T.nonarchimedeanGroup
  let : Nontrivial P.obj := hP.nontrivial hr
  have hfin := hP.hasFiniteLength
  obtain ⟨S, hS⟩ := hP.exists_isIrreducibleSocle_of_jacquetMultiplicityOne hr hmult
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  let τs := (coveredLeviBlockRealPowerTwist B σ T ε (fun _ => s)).obj τ
  let ωs := (coveredLeviBlockRealPowerCharacter B σ (fun _ => s)).comp
    (Subgroup.inclusion (center_le_leviPreimage B σ)) * ω
  have hτs := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B σ T ε n hn
    (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π (fun _ => s) ω τ hτ
  obtain ⟨hτsa, ⟨bτs⟩⟩ := IsGenuineMetaplecticTensorProduct.admissible_and_isUnitarizable
    B n σ hn T ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i))
    hB _ (fun i => (hunitary i).1) (fun i => (hunitary i).2) ωs τs hτs
  let I := kpNormalizedInduction σ T hn ε B
  have hIsa := isAdmissible_kpNormalizedInduction σ T hn B ε τs hτsa
  have hIsu : IsUnitarizable (I.obj τs).obj.representation :=
    ⟨kpNormalizedInductionPositiveForm σ T hn B ε τs bτs⟩
  have hss := admissibleUnitarySemisimplicity σ.Extension
    (Aubert.General.compactOpenCofinal_of_nonarchimedean σ.Extension) _ _ hIsa hIsu
  let twist := kpRealPowerTwist (inl σ) (projection σ) T.continuous_projection
    (projection_inl σ) ε s
  let eT : twist.obj P ≅ I.obj τs :=
    twist.mapIso e.symm ≪≫ kpNormalizedInductionConstRealPowerTwistIso σ T hn ε B s τ
  have hssP := Langlands.Representation.isSemisimpleRepresentation_of_equiv hss
    (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso eT.symm))
  let eS := (twistSubrepresentationOrderIso (kpRealPowerCharacter (projection σ) s)
    P.obj.representation).trans
      (Subrepresentation.subrepresentationSubmoduleOrderIso
        (ρ := (twist.obj P).obj.representation))
  have hc : ComplementedLattice (Subrepresentation P.obj.representation) :=
    eS.complementedLattice_iff.mpr ((isSemisimpleModule_iff _ _).mp
      ((_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hssP))
  exact Classification.ShiftedHighestDerivative.isIrreducible_of_complemented_of_isIrreducibleSocle
    hfin hc hS (𝟙 P.obj) (fun _ _ h => h)

end Langlands.KazhdanPatterson
