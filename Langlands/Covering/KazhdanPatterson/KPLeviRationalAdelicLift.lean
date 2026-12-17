import Langlands.Covering.KazhdanPatterson.KPLeviFullAdelicBlock
import Langlands.Covering.KazhdanPatterson.KPLeviPrincipalPower

/-! # Adelic block lifts preserving the rational splitting -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear KTheory Global Covering.GenuineAutomorphic
open Automorphic (blockShapeSingleEmbedding)
open NormalizedTwoCocycle.Extension (inl)
open private placeEval map_kpNumberFieldAdelicProjection map_blockShapeSingleEmbedding from
  Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationProof
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "E" X:arg => (KPTraceCoverData.datum X).cocycle
local notation "P" X:arg => kpNumberFieldAdelicProjection (KPTraceCoverData.datum X)
open Filter
open scoped _root_.Topology

theorem determinant_rationalLift (x : GeneralLinear r K) :
    determinant ((P C) (C.rationalLift x)) = diagonalUnits K (determinant x) := by
  rw [WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor]
  change determinant (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) x) = _
  rw [Matrix.GeneralLinearGroup.map_det]
  rfl

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

private theorem exists_rationalAdelicBlock (i : Fin B.length) :
    ∃ F : (E (X i)).Extension →* (E C).Extension,
      (∀ x v, (F x).right v = ambientBlock B i (x.right v)) ∧
      (∀ x, determinant ((P (X i)) x) ∈ principalPowerLevel hζ →
        F x = C.fullAdelicBlock B X hr i x) ∧
      ∀ x, F ((X i).rationalLift x) = C.rationalLift (ambientBlock B i x) := by
  let f := C.fullAdelicBlock B X hr i
  let d := determinant.comp (P (X i))
  let g := C.rationalLift.comp (ambientBlock B i)
  let J := (principalPowerLevel hζ).toSubgroup
  have h (x) : (f ((X i).rationalLift x)).right = (g x).right := by
    apply RestrictedProduct.ext
    intro v
    exact (C.fullAdelicBlock_right B X hr i _ v).trans
      (map_blockShapeSingleEmbedding (algebraMap K (placeCompletion K v)) B i x).symm
  have he (x) (hx : d ((X i).rationalLift x) ∈ J) : f ((X i).rationalLift x) = g x := by
    change determinant ((P (X i)) ((X i).rationalLift x)) ∈ principalPowerLevel hζ at hx
    rw [determinant_rationalLift,mem_principalPowerLevel_iff] at hx
    let y : determinantPowerSubgroup n (B.size i) K := ⟨x,hx⟩
    exact (C.fullAdelicBlock_eq B X hr i ((X i).rationalPowerLift y)).trans
      (C.adelicBlockInclusion_rationalPowerLift B X hr i y)
  obtain ⟨δ,hδ,hd⟩ := exists_correctedLift (E C) f d hζ C.ε J
    (pow_mem_principalPowerLevel hζ) (X i).rationalLift g h he
  refine ⟨correctedLift (E C) f d δ,?_,fun _ hx => correctedLift_eq _ _ _ _ (hδ hx),hd⟩
  intro x v
  rw [correctedLift_right]
  exact C.fullAdelicBlock_right B X hr i x v

/-- An adelic block lift respecting the full rational splitting. -/
def rationalAdelicBlock (i : Fin B.length) : (E (X i)).Extension →* (E C).Extension :=
  (C.exists_rationalAdelicBlock B X hr i).choose

@[simp] theorem rationalAdelicBlock_right (i : Fin B.length) (x : (E (X i)).Extension)
    (v : KTheory.NumberFieldPlace K) :
    (C.rationalAdelicBlock B X hr i x).right v = ambientBlock B i (x.right v) :=
  (C.exists_rationalAdelicBlock B X hr i).choose_spec.1 x v

theorem rationalAdelicBlock_eq (i : Fin B.length) (x : (E (X i)).Extension)
    (hx : determinant ((P (X i)) x) ∈ principalPowerLevel hζ) :
    C.rationalAdelicBlock B X hr i x = C.fullAdelicBlock B X hr i x :=
  (C.exists_rationalAdelicBlock B X hr i).choose_spec.2.1 x hx

@[simp] theorem rationalAdelicBlock_rationalLift (i : Fin B.length) (x : GeneralLinear (B.size i) K) :
    C.rationalAdelicBlock B X hr i ((X i).rationalLift x) = C.rationalLift (ambientBlock B i x) :=
  (C.exists_rationalAdelicBlock B X hr i).choose_spec.2.2 x

theorem rationalAdelicBlock_idelePower (i : Fin B.length) (x : (X i).idelePower) :
    C.rationalAdelicBlock B X hr i x.val =
      C.adelicBlockInclusion B X hr i ⟨x.val,(X i).idelePower_le_adelicPower x.property⟩ := by
  refine (C.rationalAdelicBlock_eq B X hr i x.val ?_).trans (C.fullAdelicBlock_eq B X hr i
    ⟨x.val,(X i).idelePower_le_adelicPower x.property⟩)
  obtain ⟨a,ha⟩ : ∃ a : Ideles K, a ^ n = determinant ((P (X i)) x.val) := x.property
  rw [← ha]
  exact pow_mem_principalPowerLevel hζ _

@[simp] theorem rationalAdelicBlock_inl (i : Fin B.length) (a : rootsOfUnity n K) :
    C.rationalAdelicBlock B X hr i (inl (E (X i)) a) = inl (E C) a :=
  (C.rationalAdelicBlock_idelePower B X hr i ⟨_,(X i).inl_mem_idelePower a⟩).trans
    (C.adelicBlockInclusion_inl B X hr i a)

theorem rationalAdelicBlock_projection (i : Fin B.length) (x : (E (X i)).Extension) :
    (P C) (C.rationalAdelicBlock B X hr i x) =
      blockShapeSingleEmbedding B (Adeles K) i ((P (X i)) x) := by
  suffices he : ∀ v : KTheory.NumberFieldPlace K,
      Matrix.GeneralLinearGroup.map (placeEval v) ((P C) (C.rationalAdelicBlock B X hr i x)) =
      Matrix.GeneralLinearGroup.map (placeEval v)
        (blockShapeSingleEmbedding B (Adeles K) i ((P (X i)) x)) by
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    apply kpNumberFieldAdeleEquiv.symm.injective
    apply RestrictedProduct.ext
    intro v
    exact congrArg (fun z : GeneralLinear r (placeCompletion K v) => z a b) (he v)
  intro v
  rw [map_kpNumberFieldAdelicProjection,map_blockShapeSingleEmbedding,
    map_kpNumberFieldAdelicProjection,rationalAdelicBlock_right]

theorem continuous_rationalAdelicBlock (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    Continuous (C.rationalAdelicBlock B X hr i) := by
  let := C.topology
  let := (X i).topology
  let := C.group
  let := (X i).group
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let := (X i).datum.adelic_isTopologicalGroup (X i).levels
  have hc : Continuous (determinant.comp (P (X i))) :=
    Matrix.GeneralLinearGroup.continuous_det.comp
      (kpNumberFieldAdelicProjection_continuous (X i).datum (X i).levels (X i).proj)
  apply continuous_of_continuousAt_one (C.rationalAdelicBlock B X hr i)
  apply (C.continuous_fullAdelicBlock B X hr i).continuousAt.congr
  have h : determinant.comp (P (X i)) 1 ∈ principalPowerLevel hζ := by
    rw [map_one]
    exact (principalPowerLevel hζ).one_mem
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((principalPowerLevel hζ).isOpen.mem_nhds h)]
    with x hx using (C.rationalAdelicBlock_eq B X hr i x hx).symm

end Langlands.KazhdanPatterson.KPTraceCoverData
