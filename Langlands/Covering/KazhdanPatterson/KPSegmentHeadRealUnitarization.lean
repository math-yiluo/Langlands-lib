import Langlands.Covering.KazhdanPatterson.KPCasselmanUnitarity
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityProof

/-! # The unitarizing real determinant twist of a segment head -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open MeasureTheory (Measure)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u v

/-- The determinant exponent for unitarizing a segment head, relative to a
determinant exponent `t` that unitarizes the base central character. -/
def KPSegment.headUnitarizingExponent
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Type u} [CommGroup A]
    {G : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) A}
    {D : ∀ s : ℕ, LocalSplitData (projection (G s))} {ε : FaithfulCoefficientCharacter A}
    (Δ : KPSegment.{u, u, v} G D ε) (t : ℝ) : ℝ :=
  t - Δ.averageExponent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private theorem isUnitarizable_realPowerTwist_of_unitaryCenter
    {r : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (T : LocalSplitData (projection σ)) (hr : 0 < r)
    (L : KPGenuineSmoothRep.{u, u} σ T.topology ε)
    (hirr : letI := T.topology; L.obj.IsIrreducible)
    (hadm : letI := T.topology; L.obj.IsAdmissible)
    (hstrict : HasStrictUnitaryKPJacquetSpectra σ T hn ε L)
    (s : ℝ)
    (hs : letI := T.topology; Nonempty (UnitaryCentralCharacter
      (Langlands.twist (kpRealPowerCharacter (projection σ) s) L.obj.representation))) :
    letI := T.topology
    IsUnitarizable (Langlands.twist (kpRealPowerCharacter (projection σ) s) L.obj.representation) := by
  let : TopologicalSpace σ.Extension := T.topology
  let : IsTopologicalGroup σ.Extension := T.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := T.locallyCompactSpace
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let Ls := (kpRealPowerTwist (inl σ) (projection σ) T.continuous_projection
    (projection_inl σ) ε s).obj L
  let χ := kpRealPowerCharacter (projection σ) s
  have hχ := isOpen_ker_kpRealPowerCharacter (projection σ) T.continuous_projection s
  exact kpIsUnitarizable_of_strictMaximalJacquetSpectra σ T hn ε kpCasselmanSufficiency
    hr Ls (Measure.haar : Measure Q)
    ((SmoothRep.isIrreducible_twist_iff χ hχ L.obj).mpr hirr)
    ((SmoothRep.isAdmissible_twist_iff χ hχ L.obj).mpr hadm) hs (hstrict s hs)

section Unitarize

variable {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}

local notation "G" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c)

private theorem segmentHead_isUnitarizable_of_strictUnitarySpectra
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ.val ω L)
    (hstrict : HasStrictUnitaryKPJacquetSpectra (G Δ.val.degree) (D Δ.val.degree) hn ε L)
    (t : ℝ)
    (cbase : letI := (D Δ.val.rank).topology
      UnitaryCentralCharacter (Langlands.twist
        (kpRealPowerCharacter (projection (G Δ.val.rank)) t) Δ.val.base.obj.representation)) :
    letI := (D Δ.val.degree).topology
    IsUnitarizable (Langlands.twist
      (kpRealPowerCharacter (projection (G Δ.val.degree)) (t - Δ.val.averageExponent))
      L.obj.representation) := by
  let σ := G Δ.val.degree
  let T := D Δ.val.degree
  let : TopologicalSpace σ.Extension := T.topology
  let HasUnitaryCenter (s : ℝ) := Nonempty (UnitaryCentralCharacter
    (Langlands.twist (kpRealPowerCharacter (projection σ) s) L.obj.representation))
  have hex : ∃ s : ℝ, HasUnitaryCenter s :=
    IsKPSegmentHead.exists_kpRealPower_unitaryCentralCharacter hn hA K H c D ε hL
  let s := hex.choose
  have hs : HasUnitaryCenter s := hex.choose_spec
  have he : s = t - Δ.val.averageExponent := IsKPSegmentHead.unitary_twist_exponent_eq hn hA K H c D ε
    hL t s cbase (Classical.choice hs)
  exact isUnitarizable_realPowerTwist_of_unitaryCenter σ T Δ.val.degree_pos L
    (Δ.head_isIrreducible ω L hL) (IsKPSegmentHead.isAdmissible Δ hL) hstrict
    (t - Δ.val.averageExponent) (Eq.mp (congrArg HasUnitaryCenter he) hs)

end Unitarize

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  {hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F)}
  {ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F}
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  {D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}

local notation "K₀" => fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G₀" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K₀ s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c)

include hH hψ in
set_option maxHeartbeats 1000000 in
private theorem segmentHead_strictUnitarySpectra
    (Δ : KPCuspidalSegment.{u, u} hn hA K₀ H c D ε)
    {ω : Subgroup.center (G₀ Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (G₀ Δ.val.degree) (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K₀ H c D ε Δ.val ω L) :
    HasStrictUnitaryKPJacquetSpectra (G₀ Δ.val.degree) (D Δ.val.degree) hn ε L := by
  let Δ₀ := Δ.val
  let : TopologicalSpace (G₀ Δ₀.degree).Extension := (D Δ₀.degree).topology
  have hirr := Δ.property.1.1
  have hcusp := Δ.property.1.2
  have hexp := Δ.property.2
  have hconst := kpSegmentSocleHead F n hζ hn hA H hH c hc ψ hψ D ε
  obtain ⟨Z, hZ⟩ := IsKPSegmentHead.exists_kpSegmentSocle hn hA K₀ H c D ε Δ₀ ω
    (fun m τ τ' h h' => by
      obtain ⟨⟨Z, hZ, -, -⟩, -⟩ := hconst Δ₀ hirr hcusp hexp m ω τ τ' h h'
      exact ⟨Z, hZ⟩) L hL
  have hJac := kpSegmentJacquet F n hζ hn hA H hH c hc ψ hψ D ε
    Δ₀ hirr hcusp hexp ω Z L hZ hL
  have hzero (i : Fin (Δ₀.degree - 1)) (h : ¬ Δ₀.rank ∣ i.val + 1) :
      Subsingleton ((kpNormalizedJacquet (G₀ Δ₀.degree) (D Δ₀.degree) hn ε
        (kpMaximalJacquetShape Δ₀.degree i)).obj L).obj :=
    (hJac.2.1 (i.val + 1) (Nat.succ_pos _) (by have := i.isLt; omega) h).2
  let compare (s : ℕ) (hs : 0 < s) (B : BlockShape s) :=
    blsBlockMapData_of_finiteCoefficients hs B (fun i => hc _) (hc s)
      (fun i => ψ _) (ψ s) n hn hA H c (kpHilbertPairing_mul_swap hζ H hH)
      (fun i => hψ _) (hψ s)
  have hhead (δ : KPSegment.{u, u, u} G₀ D ε)
      (hirrδ : letI := (D δ.rank).topology; δ.base.obj.IsIrreducible)
      (hcuspδ : letI := (D δ.rank).topology;
        IsKPQuasicuspidal (G₀ δ.rank) (D δ.rank) hn δ.base.obj.representation)
      (hexpδ : IsKPReducibilityExponent hn hA K₀ H c D ε δ.rank_pos δ.base δ.exponent) :
      ∃ (ω' : Subgroup.center (G₀ δ.degree).Extension →* ℂˣ)
        (L' : KPGenuineSmoothRep.{u, u} (G₀ δ.degree) (D δ.degree).topology ε),
        IsKPSegmentHead hn hA K₀ H c D ε δ ω' L' :=
    exists_kpSegmentHead_of_inducingTensor hn hA K₀ H c D ε δ
      (compare δ.degree δ.degree_pos δ.shape)
      (fun ω' τ τ' h h' => by
        obtain ⟨-, ⟨L', hL', -, -⟩⟩ := hconst δ hirrδ hcuspδ hexpδ _ ω' τ τ' h h'
        exact ⟨L', hL'⟩)
      (exists_kpSegmentInducingTensor hζ hn hA H hH c hc ψ hψ K₀ (fun _ => rfl) D ε
        kpMetaplecticTensorProduct δ hirrδ _)
  have hcuts (q : ℕ) (hq : 0 < q) (hqm : q < Δ₀.length) :
      IsKPTerminalSplitJacquetTensor hn hA K₀ H c D ε Δ₀ ω L q hq hqm := by
    obtain ⟨ω₁, L₁, hL₁⟩ := hhead (Δ₀.terminal q hqm) hirr hcusp hexp
    obtain ⟨ω₂, L₂, hL₂⟩ := hhead (Δ₀.initial q hq) hirr hcusp hexp
    exact ⟨compare Δ₀.degree Δ₀.degree_pos (Δ₀.terminalSplitShape q hq hqm), ω₁, ω₂, L₁, L₂,
      hL₁, hL₂, hJac.2.2.2 q hq hqm ω₁ ω₂ L₁ L₂ hL₁ hL₂ _⟩
  exact IsKPSegmentHead.hasStrictUnitaryKPJacquetSpectra_of_orderedCuts hn hA K₀ H c D ε
    Δ₀ ω L hL hirr hexp.1 hzero hcuts

include hH hψ in
/-- The real twist that unitarizes the base central character, minus the mean
member exponent, makes the segment head unitarizable. -/
theorem IsKPSegmentHead.isUnitarizable_realPowerTwist
    (Δ : KPCuspidalSegment.{u, u} hn hA K₀ H c D ε)
    {ω : Subgroup.center (G₀ Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (G₀ Δ.val.degree) (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K₀ H c D ε Δ.val ω L) (t : ℝ)
    (cbase : letI := (D Δ.val.rank).topology
      UnitaryCentralCharacter (Langlands.twist
        (kpRealPowerCharacter (projection (G₀ Δ.val.rank)) t) Δ.val.base.obj.representation)) :
    letI := (D Δ.val.degree).topology
    IsUnitarizable (Langlands.twist
      (kpRealPowerCharacter (projection (G₀ Δ.val.degree)) (Δ.val.headUnitarizingExponent t))
      L.obj.representation) := by
  exact segmentHead_isUnitarizable_of_strictUnitarySpectra (K := K₀) Δ hL
    (segmentHead_strictUnitarySpectra hζ hH hψ Δ hL) t cbase

end Langlands.KazhdanPatterson
