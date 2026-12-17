import Langlands.Covering.KazhdanPatterson.KPLeviTensorOccurrence
import Langlands.Covering.KazhdanPatterson.KPLeviTameInduction
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth

/-! # Spherical induction from a Levi receiving a map of discrete block spaces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl)
open CompletionPadic PadicField.TopologicalData Filter
open ProductDetection (powerBlockHom)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (v : Global.FinitePlace K)
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
variable (C : KPTraceCoverData hζ (r+1) c) {l : Fin k → ℕ} (hs : ∑ i, (l i + 1) = r+1)
  (hk : 1 < k) (X : ∀ i, KPTraceCoverData hζ (l i + 1) c)
  (S : ∀ i, C.CoveredBlockSummand (kpLeviShape l hs) i)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "D" => C.tameSplit v hv
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "L" => kpLeviShape l hs
local notation "κ" => (fun i : Fin k => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 (X i).hc (X i).ρ)
local notation "d" => (fun i : Fin k => (X i).tameSplit v hv)
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "hA" => kpFinitePlace_rootsOfUnity_pow (n := n) v
local notation "M" => leviPreimage L σ
local notation "ρ" => (fun i : Fin k => C.coveredBlockLocalAction hs X i (S i) v (Nat.succ_pos r))

namespace KPTraceCoverData

/-- A spherical parameter of normalized induction from a local Levi model.
The discrete block spaces map into the Levi space equivariantly under
local determinant powers. -/
def HasBlockInduction (ϖ : Fvˣ) (u : Eigenvalues (r+1)) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : ∀ i, MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup L i)) := fun _ => borel _
  letI := (D).topology
  letI : MeasurableSpace G := borel _
  ∃ (R : Type) (_ : NormedAddCommGroup R) (_ : InnerProductSpace ℂ R)
    (ξ : Representation ℂ M R) (Z : Submodule ℂ R)
    (Y : GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion L σ) εv)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle L κ Hv c) σ (MonoidHom.id _)
      ((L).leviEmbedding Fv))
    (hY : HasUnitaryLocalModel Y.obj.representation ξ Z),
    HasEquivariantBlockMap ρ (fun i => (S i).W) ξ Z
      (powerBlockHom L hA κ Hv c σ m (lt_trans Nat.zero_lt_one hk))
      (blockCoverPowerSubgroup L n κ Hv c).subtype ∧
    let I := ((kpNormalizedInduction σ D hn εv L).obj Y).obj
    ∃ (μ : Measure G) (_ : μ.IsHaarMeasure) (hd : Module.finrank ℂ (fixedVectors I.representation
        (D).lift.range) = 1), u = C.tameModelParameter v hv μ ϖ I.representation
          (isAdmissible_kpNormalizedInduction σ D hn L εv Y hY.2.1) hd

variable {C v hv hs hk X S} (hε : ∀ i, (X i).ε = C.ε)
local notation "B" => (fun i => KPDiscreteLeviBlock.ofCoveredBlock C hs (Nat.succ_pos r) X i (hε i) (S i))

/-- The same discrete block summands give the required inducing tensor
product for every choice of their local models. -/
theorem HasBlockInduction.inducedLeviLine {ϖ : Fvˣ} {u : Eigenvalues (r+1)}
    (h : C.HasBlockInduction v hv hs hk X S ϖ u) (A : ∀ i, (X i).TameLeviLine v hv)
    (hline : ∀ i, (B i).IsLine v hv (A i)) :
    C.HasInducedLeviLine v hv B hs hk hε ϖ A u := by
  let := C.topology
  let := C.datum.adelicTopology
  let : ∀ i, MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup L i)) := fun _ => borel _
  let := (D).topology
  let : MeasurableSpace G := borel _
  obtain ⟨R,add,ip,ξ,Z,Y,m,hY,hT,μ,hμ,hd,hu⟩ := h
  let : ∀ i : Fin k, TopologicalSpace (twistedBlockCocycle L κ Hv c i).Extension :=
    fun i => (d i).topology
  obtain ⟨ω,hω⟩ := hT.metaplecticTensor («D» := D) («d» := d) (τ := Y)
    («σ» := σ) (ε := εv) («κ» := κ) (H := Hv) (c := c) («B» := L) (m := m)
    («hA» := hA) (hB := lt_trans Nat.zero_lt_one hk) («ρ» := ρ) (W := fun i => (S i).W) (ξ := ξ) (Z := Z)
    (π := fun i => (A i).asGenuine (hε i)) hn
    (fun i => KPDiscreteLeviBlock.ofCoveredBlock_dense C hs (Nat.succ_pos r) X i (hε i) (S i) v hv
      (A i) (hline i)) hY
  let I := (kpNormalizedInduction σ D hn εv L).obj Y
  have ha := isAdmissible_kpNormalizedInduction σ D hn L εv Y hY.2.1
  have hχ := kpNormalizedInduction_hasCentralCharacter σ D hn εv L ω Y hω.2.1
  have : Module.Finite ℂ (fixedVectors I.obj.representation (D).lift.range) :=
    ha.2 (kpLiftOpenSubgroup σ D)
  have : Nontrivial (fixedVectors I.obj.representation (D).lift.range) :=
    Module.finrank_pos_iff.mp (show 0 < Module.finrank ℂ (fixedVectors I.obj.representation (D).lift.range)
      from lt_of_lt_of_eq Nat.zero_lt_one hd.symm)
  obtain ⟨x,hx⟩ := exists_ne (0 : fixedVectors I.obj.representation (D).lift.range)
  have hx' : x.val ≠ 0 := fun e => hx (Subtype.ext e)
  have hχω (a) : ω ⟨inl σ a, (σ).inl_mem_center a⟩ = (εv).val a := by
    apply Units.ext
    apply smul_left_injective ℂ hx'
    exact (hχ ⟨inl σ a,(σ).inl_mem_center a⟩ x.val).symm.trans (I.property a x.val)
  exact ⟨μ,hμ,I.obj,inferInstance,inferInstance,I.obj.representation,ha,hd,x,ω,hχω,m,ω,Y,
    Representation.IntertwiningMap.id _,hx',hχ,hu,hω⟩

end KPTraceCoverData

variable {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- Spherical inductions receiving the same family of genuine discrete
covered block spaces give a permitted proper Levi parameter. -/
theorem KPLeviParameter.of_blockInduction [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hε : ∀ i, (X i).ε = C.ε)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (h : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ hvV : v ∉ V,
      ∀ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ},
        IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ →
          C.HasBlockInduction v hv hs hk X S ϖ (u ⟨v,hvV⟩)) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u := by
  apply KPLeviParameter.of_inducedLeviLine (C := C)
    («B» := fun i => KPDiscreteLeviBlock.ofCoveredBlock C hs (Nat.succ_pos r) X i (hε i) (S i))
    h1 hk hs hε e he
  filter_upwards [h] with w hw hwV ht ϖ hϖ A hline
  exact (hw hwV ht hϖ).inducedLeviLine hε A hline

end Langlands.KazhdanPatterson
