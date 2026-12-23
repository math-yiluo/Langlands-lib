import Langlands.Covering.KazhdanPatterson.KPLeviSphericalRestriction

/-! # Levels uniform in the discrete spectrum of every standard Levi -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 60000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear Langlands.Analysis Langlands.UnitaryOccurrence Filter _root_.Topology
open Global KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Covering.GenuineAutomorphic
open scoped Classical
open private eventually_liftedLevel_mem from Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalComponentProof
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r s : ℕ} {c : ℤ}
  (X : KPTraceCoverData hζ s c) (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
local notation "b" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "P" Y:arg => kpNumberFieldAdelicProjection (KPTraceCoverData.datum Y)

/-- Openness of the place level and triviality of the determinant correction there. -/
def HasUncorrectedLevel : Prop :=
  letI := X.topology
  IsOpen (X.datum.liftedLevel b : Set (X.datum.localCocycle b).Extension) ∧
    ∀ x ∈ X.datum.liftedLevel b,
      determinant ((P X) (X.datum.localEmbedding b x)) ∈ principalPowerLevel hζ

theorem eventually_uncorrectedLevel : ∀ᶠ w in cofinite, X.HasUncorrectedLevel w := by
  let := X.topology
  let := X.group
  let := X.datum.adelicTopology
  have hc : Continuous (determinant.comp (P X)) :=
    Matrix.GeneralLinearGroup.continuous_det.comp
      (kpNumberFieldAdelicProjection_continuous X.datum X.levels X.proj)
  have h : determinant.comp (P X) 1 ∈ principalPowerLevel hζ := by
    rw [map_one]
    exact (principalPowerLevel hζ).one_mem
  have hco : Tendsto (Sum.inl : Global.FinitePlace K → KTheory.NumberFieldPlace K) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  have hU := hc.continuousAt.preimage_mem_nhds ((principalPowerLevel hζ).isOpen.mem_nhds h)
  exact hco.eventually (X.levels.and (eventually_liftedLevel_mem X.datum hU))

/-- A common set of good places for the lower rank covers of all blocks. -/
def HasUniformLevels : Prop := ∀ m : ℕ, m ≤ r → (C.inRank (m+1)).HasUncorrectedLevel v

theorem eventually_uniformLevels : ∀ᶠ w in cofinite, C.HasUniformLevels w := by
  have hall : ∀ᶠ w in cofinite, ∀ i : Fin (r+1), (C.inRank (i.val+1)).HasUncorrectedLevel w :=
    eventually_all.mpr fun i => (C.inRank (i.val+1)).eventually_uncorrectedLevel
  exact hall.mono fun _ hw i hi => hw ⟨i,Nat.lt_succ_of_le hi⟩

variable (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (B : BlockShape (r+1))
  (Y : ∀ i, KPTraceCoverData hζ (B.size i) c) (i : Fin B.length)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "U" => (C.tameSplit v hv).lift.range.comap (leviPreimage B σ).subtype
local notation "J" => C.twistedLeviEmbedding v B

theorem fullBlockInclusion_level (h : (Y i).HasUncorrectedLevel v)
    (x : ((Y i).datum.localCocycle b).Extension) (hx : x ∈ (Y i).datum.liftedLevel b) :
    ∃ y ∈ U, J y = C.fullBlockInclusion B Y i ((Y i).datum.localEmbedding b x) := by
  let z := C.tamePlaceBlock B Y (Nat.succ_pos r) b i x
  obtain ⟨t,ht⟩ := (C.traceLocalEquiv v).surjective z
  have hm : t ∈ leviPreimage B σ := by
    refine ⟨leviBlockInclusion B i x.right,?_⟩
    change ambientBlock B i x.right = t.right
    rw [← C.traceLocalEquiv_right v t,ht]
    exact (C.tamePlaceBlock_right B Y (Nat.succ_pos r) b i x).symm
  refine ⟨⟨t,hm⟩,(C.traceLocalEquiv_level v hv t).mp ?_,Subtype.ext ?_⟩
  · rw [ht]
    exact C.tamePlaceBlock_level B Y (Nat.succ_pos r) b i hv x hx
  · change C.twistedEmbedding v t =
      C.rationalAdelicBlock B Y (Nat.succ_pos r) i ((Y i).datum.localEmbedding b x)
    rw [twistedEmbedding,C.traceLocalEquiv_embedding v,ht,C.rationalAdelicBlock_eq B Y _ i _ (h.2 x hx),
      C.fullAdelicBlock_localEmbedding]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem fullBlockInclusion_fixed (π : coveredLevi (P C) B →* (E →L[ℂ] E))
    (h : (Y i).HasUncorrectedLevel v) (hf : C.HasLeviFixed v hv B π) :
    fixedSpace (π.comp ((C.fullBlockInclusion B Y i).comp ((Y i).datum.localEmbedding b)))
      ((Y i).datum.liftedLevel b) ≠ ⊥ := by
  apply ne_bot_of_le_ne_bot hf
  intro x hx
  apply mem_fixedSpace.mpr
  intro y hy
  obtain ⟨z,hz,he⟩ := C.fullBlockInclusion_level v hv B Y i h y hy
  change π (C.fullBlockInclusion B Y i ((Y i).datum.localEmbedding b y)) x = x
  rw [← he]
  exact mem_fixedSpace.mp hx z hz

end Langlands.KazhdanPatterson.KPTraceCoverData
