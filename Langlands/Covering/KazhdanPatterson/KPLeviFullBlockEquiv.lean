import Langlands.Covering.KazhdanPatterson.KPLeviRationalAdelicLift
import Langlands.Covering.KazhdanPatterson.KPLeviBlockHomeomorph

/-! # Full KP block isomorphism over the adeles -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear KTheory Global Covering.GenuineAutomorphic
open Automorphic (blockShapeSingleEmbedding)
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "E" X:arg => (KPTraceCoverData.datum X).cocycle
local notation "P" X:arg => kpNumberFieldAdelicProjection (KPTraceCoverData.datum X)
variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

/-- Inclusion with codomain the specified single covered block of the Levi. -/
def toCoveredBlock (i : Fin B.length) : (E (X i)).Extension →* coveredBlock (P C) B i :=
  let f := (C.rationalAdelicBlock B X hr i).codRestrict (coveredLevi (P C) B) fun x =>
    ⟨Pi.mulSingle i ((P (X i)) x), (C.rationalAdelicBlock_projection B X hr i x).symm⟩
  f.codRestrict _ fun x => (mem_coveredBlock_iff _).mpr
    ⟨_,(C.rationalAdelicBlock_projection B X hr i x).symm⟩

@[simp] theorem toCoveredBlock_projection (i : Fin B.length) (x : (E (X i)).Extension) :
    coveredBlockProjection (P C) B i (C.toCoveredBlock B X hr i x) = (P (X i)) x := by
  apply blockShapeSingleEmbedding_injective B (Adeles K) i
  exact (blockShapeSingleEmbedding_coveredBlockProjection _).trans
    (C.rationalAdelicBlock_projection B X hr i x)

theorem toCoveredBlock_bijective (i : Fin B.length) :
    Function.Bijective (C.toCoveredBlock B X hr i) := by
  let f := C.toCoveredBlock B X hr i
  constructor
  · apply (injective_iff_map_eq_one f).mpr
    intro x hx
    have he : (P (X i)) x = 1 := by
      rw [← C.toCoveredBlock_projection B X hr i x,show C.toCoveredBlock B X hr i x = 1 from hx,
        map_one]
    have heq := (kpNumberFieldAdelicProjection_eq_one_iff (X i).datum x).mp he
    have h : C.rationalAdelicBlock B X hr i x = 1 := congrArg
      (fun y : coveredBlock (P C) B i => y.val.val) hx
    rw [heq,rationalAdelicBlock_inl] at h
    have hh := congrArg NormalizedTwoCocycle.Extension.left h
    exact heq.trans (NormalizedTwoCocycle.Extension.ext hh rfl)
  intro y
  obtain ⟨x,hx⟩ := kpNumberFieldAdelicProjection_surjective (X i).datum
    (coveredBlockProjection (P C) B i y)
  let t := y.val.val * (C.rationalAdelicBlock B X hr i x)⁻¹
  have ht : (P C) t = 1 := by
    dsimp only [t]
    rw [map_mul,map_inv,rationalAdelicBlock_projection,hx,
      blockShapeSingleEmbedding_coveredBlockProjection,mul_inv_cancel]
  have ha : C.rationalAdelicBlock B X hr i (inl (E (X i)) t.left) = t :=
    (C.rationalAdelicBlock_inl B X hr i t.left).trans
      ((kpNumberFieldAdelicProjection_eq_one_iff C.datum t).mp ht).symm
  refine ⟨inl (E (X i)) t.left * x,Subtype.ext (Subtype.ext ?_)⟩
  change C.rationalAdelicBlock B X hr i (_ * x) = _
  rw [map_mul,ha]
  exact inv_mul_cancel_right _ _

/-- The KP adelic cover in the rank of a block is isomorphic to that covered block. -/
def fullBlockEquiv (i : Fin B.length) : (E (X i)).Extension ≃* coveredBlock (P C) B i :=
  MulEquiv.ofBijective _ (C.toCoveredBlock_bijective B X hr i)

@[simp] theorem fullBlockEquiv_val (i : Fin B.length) (x : (E (X i)).Extension) :
    (C.fullBlockEquiv B X hr i x).val.val = C.rationalAdelicBlock B X hr i x := rfl

@[simp] theorem fullBlockEquiv_projection (i : Fin B.length) (x : (E (X i)).Extension) :
    coveredBlockProjection (P C) B i (C.fullBlockEquiv B X hr i x) = (P (X i)) x :=
  C.toCoveredBlock_projection B X hr i x

@[simp] theorem fullBlockEquiv_inl (i : Fin B.length) (a : rootsOfUnity n K) :
    C.fullBlockEquiv B X hr i (inl (E (X i)) a) =
      coveredBlockCoefficient (P C) B (inl (E C)) (kpNumberFieldAdelicProjection_inl C.datum) i a :=
  Subtype.ext (Subtype.ext (C.rationalAdelicBlock_inl B X hr i a))

theorem fullBlockEquiv_rationalLift (i : Fin B.length) (x : GeneralLinear (B.size i) K)
    (hs : (P C).comp C.rationalLift = AdelicGL.rational K r) :
    C.fullBlockEquiv B X hr i ((X i).rationalLift x) =
      coveredBlockRationalLift (P C) B C.rationalLift hs i x :=
  Subtype.ext (Subtype.ext (C.rationalAdelicBlock_rationalLift B X hr i x))

theorem fullBlockEquiv_idelePower (i : Fin B.length) (x : (X i).idelePower) :
    C.fullBlockEquiv B X hr i x.val = (C.idelePowerBlockEquiv B X hr i x).val :=
  Subtype.ext (Subtype.ext (C.rationalAdelicBlock_idelePower B X hr i x))

theorem continuous_fullBlockEquiv (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    Continuous (C.fullBlockEquiv B X hr i) := by
  let := C.topology
  let := (X i).topology
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact C.continuous_rationalAdelicBlock B X hr i

theorem isOpenMap_fullBlockEquiv (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    IsOpenMap (C.fullBlockEquiv B X hr i) := by
  let := C.topology
  let := (X i).topology
  let := C.group
  let := (X i).group
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph C.datum C.levels C.proj
  have hq := kpNumberFieldAdelicProjection_isOpenMap (X i).datum (X i).levels (X i).proj
  refine isOpenMap_of_locallyInjective_comp (C.continuous_fullBlockEquiv B X hr i)
    (continuous_coveredBlockProjection B i hp.continuous)
    (isLocallyInjective_coveredBlockProjection B i hp.isLocallyInjective) ?_
  rw [show coveredBlockProjection (P C) B i ∘ C.fullBlockEquiv B X hr i = P (X i) from
    funext (C.fullBlockEquiv_projection B X hr i)]
  exact hq

/-- Topological group isomorphism between the KP cover in block rank and
the full covered block in the ambient Levi. -/
def fullBlockHomeomorph (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    (E (X i)).Extension ≃ₜ* coveredBlock (P C) B i :=
  letI := C.topology
  letI := (X i).topology
  letI := C.datum.adelicTopology
  letI := (X i).datum.adelicTopology
  { C.fullBlockEquiv B X hr i with
    continuous_toFun := C.continuous_fullBlockEquiv B X hr i
    continuous_invFun := (C.fullBlockEquiv B X hr i).toEquiv.continuous_symm_iff.mpr
      (C.isOpenMap_fullBlockEquiv B X hr i) }
end Langlands.KazhdanPatterson.KPTraceCoverData
