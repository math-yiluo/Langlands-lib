import Langlands.Covering.KazhdanPatterson.KPReverseQuotientProducts
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitProducts

/-! # Embeddings and quotient maps for the two constituents of a segment -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPGenuineSmoothRep (𝒢 s) (LocalSplitData.topology (D s)) ε

omit [NeZero n] in
variable (hn hA K H c D ε) in
/-- The cosocle of the increasing induction of a cuspidal segment is also the socle of
its decreasing induction. -/
def KPSegmentHeadReversedSocleFor : Prop :=
  ∀ (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ) (L : 𝓡 Δ.val.degree),
    IsKPSegmentHead hn hA K H c D ε Δ.val ω L →
      IsKPSegmentReversedSocle hn hA K H c D ε Δ.val ω L

/-- The socle of a segment embeds in the product of the socles of its initial and terminal
subsegments and is a quotient of the reversed product. -/
theorem KPProductCalculus.segmentSocle_split_subrepresentation_and_reverseQuotient
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.val.length)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {ωI : Subgroup.center (𝒢 (Δ.val.initial q hq).degree).Extension →* ℂˣ}
    {ωT : Subgroup.center (𝒢 (Δ.val.terminal q hqm).degree).Extension →* ℂˣ}
    {Z : 𝓡 Δ.val.degree} {ZI : 𝓡 (Δ.val.initial q hq).degree}
    {ZT : 𝓡 (Δ.val.terminal q hqm).degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (Δ.val.initial q hq) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (Δ.val.terminal q hqm) ωT ZT) :
    IsKPSubrepresentationAndReverseQuotient hn hA
      (Δ.val.initial q hq).degree_pos (Δ.val.terminal q hqm).degree_pos
      (Δ.val.initial_degree_add_terminal_degree q hq hqm) ZI ZT Z ω := by
  obtain ⟨I, hI, hsub⟩ := hcalc.exists_initialSplit_product Δ.val Δ.property.1.1 Δ.property.1.2
    q hq hqm hZ hZI hZT
  obtain ⟨T, hT, hquot⟩ := hcalc.exists_terminalSplit_product_of_socle hrev Δ.val Δ.property.1.1
    Δ.property.1.2 Δ.property.2 q hq hqm hZ hZI hZT
  exact ⟨I, T, hI, hT, hsub, hquot⟩

private theorem KPProductCalculus.kpScalarPowerValue_segmentHead
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 Δ.degree).Extension →* ℂˣ} {L : 𝓡 Δ.degree}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) (a : Fˣ) :
    kpScalarPowerValue L a = ∏ i, kpBlockScalar Δ.shape Δ.factors a i := by
  obtain ⟨m, hm⟩ := hcalc.mapData Δ.degree Δ.degree_pos Δ.shape
  exact Δ.kpScalarPowerValue_of_head hb m hm hcalc.skew hcalc.radical (hcalc.torus _) ω L hL a

private theorem KPProductCalculus.segmentHead_scalar
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 Δ.degree).Extension →* ℂˣ} {L : 𝓡 Δ.degree}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) :
    (∀ a, ω ⟨inl (𝒢 Δ.degree) a, (𝒢 Δ.degree).inl_mem_center a⟩ = ε.val a) ∧
      ∀ a : Fˣ, (ω ⟨scalarPowerLift (𝒢 Δ.degree) n a,
        scalarPowerLift_mem_center (𝒢 Δ.degree) n hA a⟩ : ℂ) =
        ∏ i, kpBlockScalar Δ.shape Δ.factors a i :=
  (IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hL.choose_spec.choose_spec.1).blockScalar
    (hcalc.mapData Δ.degree Δ.degree_pos Δ.shape).choose
    (hcalc.mapData Δ.degree Δ.degree_pos Δ.shape).choose_spec Δ.degree_pos
    (fun i => KPSegment.member_isIrreducible Δ i hb) hcalc.skew hcalc.radical
    (hcalc.torus Δ.degree)

/-- The cosocle of a segment embeds in the product of the cosocles of its terminal and initial
subsegments and is a quotient of the reversed product. -/
theorem KPProductCalculus.segmentHead_split_subrepresentation_and_reverseQuotient
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hqc : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (𝒢 Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    {ω : Subgroup.center (𝒢 Δ.degree).Extension →* ℂˣ}
    {ωI : Subgroup.center (𝒢 (Δ.initial q hq).degree).Extension →* ℂˣ}
    {ωT : Subgroup.center (𝒢 (Δ.terminal q hqm).degree).Extension →* ℂˣ}
    {L : 𝓡 Δ.degree} {LI : 𝓡 (Δ.initial q hq).degree}
    {LT : 𝓡 (Δ.terminal q hqm).degree}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L)
    (hLI : IsKPSegmentHead hn hA K H c D ε (Δ.initial q hq) ωI LI)
    (hLT : IsKPSegmentHead hn hA K H c D ε (Δ.terminal q hqm) ωT LT)
    (hLr : IsKPSegmentReversedSocle hn hA K H c D ε Δ ω L)
    (hLIr : IsKPSegmentReversedSocle hn hA K H c D ε (Δ.initial q hq) ωI LI)
    (hLTr : IsKPSegmentReversedSocle hn hA K H c D ε (Δ.terminal q hqm) ωT LT) :
    IsKPSubrepresentationAndReverseQuotient hn hA
      (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
      ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) LT LI L ω := by
  have hLI' := hLI.choose_spec.choose_spec.2.1
  have hLT' := hLT.choose_spec.choose_spec.2.1
  obtain ⟨hgen, hsc⟩ := hcalc.segmentHead_scalar Δ hb hL
  have hLIsc := hcalc.kpScalarPowerValue_segmentHead (Δ.initial q hq) hb hLI
  have hLTsc := hcalc.kpScalarPowerValue_segmentHead (Δ.terminal q hqm) hb hLT
  have hIT := Δ.initial_degree_add_terminal_degree q hq hqm
  have hTI : (Δ.terminal q hqm).degree + (Δ.initial q hq).degree = Δ.degree :=
    (Nat.add_comm _ _).trans hIT
  have hValues (z : Fˣ) :
      (ω ⟨scalarPowerLift (𝒢 Δ.degree) n z,
        scalarPowerLift_mem_center (𝒢 Δ.degree) n hA z⟩ : ℂ) =
        kpScalarPowerValue LI z * kpScalarPowerValue LT z :=
    (hsc z).trans ((Δ.prod_kpBlockScalar_initial_terminal q hq hqm z).trans
      (congrArg₂ (· * ·) (hLIsc z).symm (hLTsc z).symm))
  have hP := hcalc.exists_pair (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
    hIT hLI' hLT' hgen hValues
  have hQ := hcalc.exists_pair (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
    hTI hLT' hLI' hgen
    (fun z => (hValues z).trans (mul_comm _ _))
  let mP := hP.choose_spec.choose
  let τP := hP.choose_spec.choose_spec.choose
  let mQ := hQ.choose_spec.choose
  let τQ := hQ.choose_spec.choose_spec.choose
  have hτP := hP.choose_spec.choose_spec.choose_spec.1
  have hτQ := hQ.choose_spec.choose_spec.choose_spec.1
  let : TopologicalSpace (𝒢 Δ.degree).Extension := (D Δ.degree).topology
  refine ⟨_, _, IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτQ,
    IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτP, ?_, ?_⟩
  · exact Δ.isSubrepresentation_terminalSplit_of_isKPSegmentReversedSocle hcalc.assoc
      hb hqc q hq hqm ω ωT ωI L LT LI hLr hLTr hLIr mQ τQ hτQ
  · exact Δ.isQuotient_initialSplit_of_isKPSegmentHead hcalc.assoc hb hqc
      q hq hqm ω ωI ωT L LI LT hL hLI hLT mP τP hτP

end Generic

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hH hψ in
/-- The segment cosocle is a decreasing-product socle for the Hilbert-pairing family. -/
theorem kpSegmentHeadReversedSocleFor :
    KPSegmentHeadReversedSocleFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε :=
  fun Δ ω L hL =>
    IsKPSegmentHead.isKPSegmentReversedSocle hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead Δ.val
      Δ.property.1.1 Δ.property.1.2 Δ.property.2 ω L hL

end Family

end Langlands.KazhdanPatterson
