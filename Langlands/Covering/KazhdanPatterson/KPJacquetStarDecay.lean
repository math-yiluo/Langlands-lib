import Langlands.Covering.KazhdanPatterson.KPFixedTraceOfValues
import Langlands.Covering.KazhdanPatterson.KPGenuineSumDetection
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviStarDetection
import Langlands.Covering.KazhdanPatterson.KPJacquetStarTranslate

/-! # Square integrability from decay on regular block stars -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection inl)
open MeasureTheory Filter LocalFieldTopology
open JacquetLanglands (IsRegularSemisimple)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n r : ℕ} {ι : Type} [Fintype ι]

/-- At each regular-power tuple require decaying sums along the first-block
uniformizer ray, with character values required only sufficiently far out. -/
def HasKPJacquetStarDecay (hn : (n : F) ≠ 0)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (V : ι → KPGenuineLeviSmoothRep.{0, 0} ((K r).pointwiseMul (determinantTwist H c))
      D.topology ε B) : Prop :=
  ∀ x : B.Levi F, (∀ l, IsRegularSemisimple (x l ^ n)) →
    ∃ v : ℕ → ℂ, Tendsto v atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      ∃ b : ι → ℂ, (∀ i, HasKPLeviStarValue hn K H c D ε B (V i)
        (kpPrefixUniformizerBlocks B 1 ^ k * x) (b i)) ∧ ∑ i, b i = v k

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem finite_change [NeZero n]
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (B : BlockShape r)
    (z w : leviPreimage B σ) (h : projection σ z.val = projection σ w.val) :
    IsOfFinOrder (z⁻¹ * w) := by
  have hk : z.val⁻¹ * w.val ∈ (inl σ).range := by
    rw [NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection, MonoidHom.mem_ker,
      map_mul, map_inv, h, inv_mul_cancel]
  obtain ⟨a, ha⟩ := hk
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, Subtype.ext ?_⟩
  change (z.val⁻¹ * w.val) ^ n = 1
  have he : a ^ n = 1 := Subtype.ext a.property
  rw [← ha, ← map_pow, he, map_one]

variable [CharZero F] [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "K" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G" => fun s => CentralTwoCocycle.pointwiseMul ((K) s) (determinantTwist H c)

include hH hψ in
set_option maxHeartbeats 1400000 in
theorem kpFixedTraceOfStarDecay (D : ∀ s, LocalSplitData (projection ((G) s)))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r) (hB : 0 < B.length)
    (V : ι → KPGenuineLeviSmoothRep.{0, 0} ((G) r) (D r).topology ε B) :
    letI := (D r).topology
    (∀ i, (V i).obj.IsAdmissible) → (∀ i, (V i).obj.HasFiniteLength) →
    HasKPJacquetStarDecay hn (K) H c (D r) ε B V → ∀ i,
      HasPositiveFixedTraceDecay (fun j => (V j).obj)
        ⟨kpLeviPrefixUniformizerPower ((G) r) B 1,
          kpLeviPrefixUniformizerPower_mem_center ((G) r) B 1⟩ i := by
  let := (D r).topology
  have := t2Space F
  have := generalLinear_t2Space F r
  have := generalLinear_locallyCompactSpace F r
  have := generalLinear_totallyDisconnectedSpace F r
  have := (D r).isTopologicalGroup
  have := (D r).t2Space
  have := (D r).locallyCompactSpace
  have := (D r).totallyDisconnectedSpace
  have : LocallyCompactSpace (leviPreimage B ((G) r)) :=
    ((B.isClosed_leviSubgroup F).preimage (D r).continuous_projection).locallyCompactSpace
  let : MeasurableSpace (leviPreimage B ((G) r)) := borel _
  have : BorelSpace (leviPreimage B ((G) r)) := ⟨rfl⟩
  intro ha hl hd i
  let a : Fin B.length → Fˣ := fun l => if l.val < 1 then
    (LocalFieldData.ofInstances F).uniformizerUnit else 1
  obtain ⟨Z, hZ, hp, hshift⟩ := kpLeviStar_translates hζ hn hA H hH c hc ψ hψ B hB a
  let S := {g | ∃ x : B.Levi F, (∀ l, IsRegularSemisimple (x l ^ n)) ∧
    g = kpLeviStar hn (K) H c B x}
  refine kpFixedTraceOfValues Measure.haar S ⟨Z, hZ⟩ _
    (finite_change _ B Z _ ?_) _ ha hl (kpGenuineSumDetection _ _ _ S ?_ V) ?_ i
  · rw [hp]
    change B.leviEmbedding F (B.blockScalarLevi F a ^ n) = projection ((G) r)
      ((NormalizedTwoCocycle.Extension.sectionMap ((G) r)
        (B.leviEmbedding F (kpPrefixUniformizerBlocks B 1))) ^ n)
    rw [map_pow, map_pow, NormalizedTwoCocycle.Extension.projection_sectionMap]
    rfl
  · intro W hw hnw
    obtain ⟨x, b, hx, hb, hw', hval⟩ := kpCoveredLeviStarDetection F n hζ hn hA H hH c hc ψ hψ
      D ε r B hB W hw hnw
    exact ⟨_, ⟨x, hx, rfl⟩, b, hb, hw', hval Measure.haar⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, htail⟩ := hd x hx
    refine ⟨v, hv, ?_⟩
    filter_upwards [htail] with k hk
    obtain ⟨b, hb, he⟩ := hk
    have Hval (j : ι) := (hb j).choose_spec Measure.haar
    choose U hU hmem htest using Hval
    refine ⟨⋂ j, U j, isOpen_iInter_of_finite hU, Set.mem_iInter.mpr ?_, fun f hf => ?_⟩
    · intro j
      rw [← hshift x hx k]
      exact hmem j
    · rw [LinearMap.sum_apply, ← he, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => htest j f (hf.trans (Set.iInter_subset _ j))

end

/-- A finite family of genuine irreducibles with unitary central characters
is square integrable if the sums of normalized Jacquet characters decay on
the regular-power star tuples along all maximal rays. -/
def KPJacquetStarDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ), 0 < r →
    ∀ (ι : Type) [Fintype ι] (π : ι → KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε),
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
      (∀ j, (π j).obj.IsAdmissible) → (∀ j, (π j).obj.IsIrreducible) →
      (∀ l : Fin (r - 1), let B := kpMaximalJacquetShape r l
        HasKPJacquetStarDecay hn K H c (D r) ε B
          (fun j => (kpNormalizedJacquet (G r) (D r) hn ε B).obj (π j))) →
      ∀ i, Nonempty (UnitaryCentralCharacter (π i).obj.representation) →
        (π i).obj.IsSquareIntegrableModuloCenter μ

set_option maxHeartbeats 1400000 in
theorem kpJacquetStarDecay : KPJacquetStarDecayStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r hr ι _ π
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let : MeasurableSpace ((G r).Extension ⧸ Subgroup.center (G r).Extension) := borel _
  have : BorelSpace ((G r).Extension ⧸ Subgroup.center (G r).Extension) := ⟨rfl⟩
  intro Q μ _ ha hir hd i hu
  apply kpJacquetTraceDecay F r n hr hn (G r) (D r) ε ι π i μ ha hu
  intro l
  let B := kpMaximalJacquetShape r l
  exact kpFixedTraceOfStarDecay hζ hn hA H hH c hc ψ hψ D ε B (show 0 < 2 by decide)
    (fun j => (kpNormalizedJacquet (G r) (D r) hn ε B).obj (π j))
    (fun j => kpJacquetAdmissibility F r n (G r) (D r) hn B (π j).obj (ha j))
    (fun j => kpNormalizedJacquet_hasFiniteLength_of_isIrreducible (G r) (D r) hn ε B (π j) (hir j))
    (hd l) i

end Langlands.KazhdanPatterson
