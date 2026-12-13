import Langlands.Covering.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityProof
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter

/-! # The Jacquet module of a two-term covering segment head -/

noncomputable section

namespace Langlands.KazhdanPatterson.LiftExponent

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open CategoryTheory MeasureTheory

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "G" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
set_option quotPrecheck false in
local notation "Rep" => fun s : ℕ => KPGenuineSmoothRep.{0, 0} (G s) (D s).topology ε

/-- The Jacquet module is a tensor of the indicated factors for some block comparison. -/
def JacquetTensor {r : ℕ} (L : Rep r) (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (B : BlockShape r) (hB : 0 < B.length) (π : ∀ i : Fin B.length, Rep (B.size i)) : Prop :=
  ∃ m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F),
    IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) hB π ω ((kpNormalizedJacquet (G r) (D r) hn ε B).obj L)

private theorem changeShape {r : ℕ} (L : Rep r) (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (B B' : BlockShape r) (h : B = B') (hB : 0 < B.length) (hB' : 0 < B'.length)
    (π : ∀ i : Fin B.length, Rep (B.size i)) (π' : ∀ i : Fin B'.length, Rep (B'.size i))
    (e : HEq π π') (hj : JacquetTensor hn hA K H c D ε L ω B hB π) :
    JacquetTensor hn hA K H c D ε L ω B' hB' π' := by
  subst B'
  obtain rfl := eq_of_heq e
  exact hj

set_option maxHeartbeats 1200000 in
private theorem twoBlocks {d : ℕ} (hd : 0 < d) (ρ : Rep d) (x : ℝ)
    (L : Rep (2 * d)) (ω : Subgroup.center (G (2 * d)).Extension →* ℂˣ)
    (hj : let δ : KPSegment.{0, 0, 0} G D ε := ⟨d, hd, ρ, x, 0, 2, Nat.zero_lt_two⟩
          JacquetTensor hn hA K H c D ε L ω δ.shape δ.length_pos δ.factorsDown) :
    JacquetTensor hn hA K H c D ε L ω (BlockShape.ofPair d d hd hd (two_mul d).symm)
      Nat.zero_lt_two (blockPairFamily (T := Rep) hd hd (two_mul d).symm
        (letI := (D d).topology; (kpRealPowerTwist (inl (G d)) (projection (G d)) (D d).continuous_projection
          (projection_inl (G d)) ε x).obj ρ) ρ) := by
  let := (D d).topology
  let δ : KPSegment.{0, 0, 0} G D ε := ⟨d, hd, ρ, x, 0, 2, Nat.zero_lt_two⟩
  let t (s : ℝ) := (kpRealPowerTwist (inl (G d)) (projection (G d)) (D d).continuous_projection
    (projection_inl (G d)) ε s).obj ρ
  let f : Fin 2 → Rep d := ![t x, ρ]
  have hf : JacquetTensor hn hA K H c D ε L ω δ.shape δ.length_pos f := by
    obtain ⟨m, hm⟩ := hj
    refine ⟨m, IsGenuineMetaplecticTensorProduct.of_block_isos δ.shape n (G δ.degree) hn
      (D δ.degree) ε (fun i => K (δ.shape.size i)) H c m hA (fun i => D (δ.shape.size i))
      δ.length_pos (π := δ.factorsDown) (π' := f) ?_ hm⟩
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
    · change t (x * (((0 : ℤ) : ℝ) + ((1 : ℕ) : ℝ))) ≅ t x
      simp only [Int.cast_zero, Nat.cast_one, zero_add, mul_one]
      exact Iso.refl _
    · change t (x * (((0 : ℤ) : ℝ) + ((0 : ℕ) : ℝ))) ≅ ρ
      simp only [Int.cast_zero, Nat.cast_zero, zero_add, mul_zero]
      exact kpRealPowerTwistZeroIso (inl (G d)) (projection (G d)) (D d).continuous_projection
        (projection_inl (G d)) ε ρ
  refine changeShape hn hA K H c D ε L ω δ.shape _ ?_ δ.length_pos _ f _ ?_ hf
  · refine BlockShape.ext_of_size rfl fun i => ?_
    fin_cases i <;> rfl
  · apply Function.hfunext rfl
    intro i j hij
    obtain rfl := eq_of_heq hij
    fin_cases i <;> rfl

set_option maxHeartbeats 2400000 in
/-- The two-term segment supplies an essentially square-integrable representation
with ordered Jacquet factors the twist by the reducibility exponent and the base. -/
theorem exists_pair [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let σ := fun s => (κ s).pointwiseMul (determinantTwist H c)
    ∀ (T : ∀ s, LocalSplitData (projection (σ s))) (d : ℕ) (hd : 0 < d)
      (ρ : KPGenuineSmoothRep.{0, 0} (σ d) (T d).topology ε),
      (letI := (T d).topology; ρ.obj.IsIrreducible) →
      (letI := (T d).topology; IsKPQuasicuspidal (σ d) (T d) hn ρ.obj.representation) →
      ∀ x : ℝ, IsKPReducibilityExponent hn hA κ H c T ε hd ρ x →
    let r := 2 * d
    letI := (T r).topology
    letI := (T r).isTopologicalGroup
    let Q := (σ r).Extension ⧸ Subgroup.center (σ r).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∃ (ω : Subgroup.center (σ r).Extension →* ℂˣ)
      (L : KPGenuineSmoothRep.{0, 0} (σ r) (T r).topology ε),
      L.obj.IsIrreducible ∧ L.obj.HasCentralCharacter ω ∧
      (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
      JacquetTensor hn hA κ H c T ε L ω (BlockShape.ofPair d d hd hd (two_mul d).symm)
        Nat.zero_lt_two (blockPairFamily (T := fun s => KPGenuineSmoothRep.{0, 0} (σ s) (T s).topology ε)
          hd hd (two_mul d).symm (letI := (T d).topology;
            (kpRealPowerTwist (inl (σ d)) (projection (σ d)) (T d).continuous_projection
              (projection_inl (σ d)) ε x).obj ρ) ρ) := by
  intro κ σ T d hd ρ hirr hq x hx r Q
  let := (T r).topology
  let := (T r).isTopologicalGroup
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let δ : KPSegment.{0, 0, 0} σ T ε := ⟨d, hd, ρ, x, 0, 2, Nat.zero_lt_two⟩
  let Δ : KPCuspidalSegment.{0, 0} hn hA κ H c T ε := ⟨δ, ⟨hirr, hq⟩, hx⟩
  let m := blsBlockMapData_of_finiteCoefficients δ.degree_pos δ.shape (fun i => hc _) (hc r)
    (fun i => ψ _) (ψ r) n hn hA H c (kpHilbertPairing_mul_swap hζ H hH)
    (fun i => hψ _) (hψ r)
  have hs := kpSegmentSocleHead F n hζ hn hA H hH c hc ψ hψ T ε δ hirr hq hx
  obtain ⟨ω, L, hL⟩ := exists_kpSegmentHead_of_inducingTensor hn hA κ H c T ε δ m
    (fun ω τ τ' ht ht' => by
      obtain ⟨-, ⟨L, hL, -, -⟩⟩ := hs m ω τ τ' ht ht'
      exact ⟨L, hL⟩)
    (exists_kpSegmentInducingTensor hζ hn hA H hH c hc ψ hψ κ (fun _ => rfl) T ε
      kpMetaplecticTensorProduct δ hirr m)
  obtain ⟨Z, hZ⟩ := IsKPSegmentHead.exists_kpSegmentSocle hn hA κ H c T ε δ ω
    (fun m' τ τ' ht ht' => by
      obtain ⟨⟨Z, hZ, -, -⟩, -⟩ := hs m' ω τ τ' ht ht'
      exact ⟨Z, hZ⟩) L hL
  have hj := kpSegmentJacquet F n hζ hn hA H hH c hc ψ hψ T ε δ hirr hq hx ω Z L hZ hL
  exact ⟨ω, L, hL.choose_spec.choose_spec.2.1, IsKPSegmentHead.hasCentralCharacter hn hA κ H c T ε hL,
    fun μ _ => kpSegmentEssentialSquareIntegrability F n hζ hn hA H hH c hc ψ hψ T ε Δ μ ω L hL,
    twoBlocks hn hA κ H c T ε hd ρ x L ω ⟨m, (hj.1 m).2⟩⟩

end Langlands.KazhdanPatterson.LiftExponent
