import Langlands.Covering.KazhdanPatterson.KPLeviRationalBlock

/-! # The KP cover of each adelic block on idelic determinant powers -/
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

/-- Restriction of the adelic extension to determinants in the group of
$n$th powers of ideles. -/
def idelePower : Subgroup (E C).Extension :=
  (powMonoidHom (α := Ideles K) n).range.comap (determinant.comp (P C))

theorem idelePower_le_adelicPower : C.idelePower ≤ C.adelicPower := by
  intro x hx v
  obtain ⟨a,ha⟩ : ∃ a : Ideles K, a ^ n = determinant ((P C) x) := hx
  rw [mem_determinantPowerSubgroup, ← map_kpNumberFieldAdelicProjection C.datum x v,
    Matrix.GeneralLinearGroup.map_det,← ha,map_pow]
  exact ⟨_,rfl⟩

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

theorem adelicBlockInclusion_projection (i : Fin B.length) (x : (X i).adelicPower) :
    (P C) (C.adelicBlockInclusion B X hr i x) =
      blockShapeSingleEmbedding B (Adeles K) i ((P (X i)) x.val) := by
  suffices he : ∀ v : KTheory.NumberFieldPlace K,
      Matrix.GeneralLinearGroup.map (placeEval v) ((P C) (C.adelicBlockInclusion B X hr i x)) =
      Matrix.GeneralLinearGroup.map (placeEval v)
        (blockShapeSingleEmbedding B (Adeles K) i ((P (X i)) x.val)) by
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    apply kpNumberFieldAdeleEquiv.symm.injective
    apply RestrictedProduct.ext
    intro v
    exact congrArg (fun z : GeneralLinear r (placeCompletion K v) => z a b) (he v)
  intro v
  rw [map_kpNumberFieldAdelicProjection,map_blockShapeSingleEmbedding,
    map_kpNumberFieldAdelicProjection,adelicBlockInclusion_right]

/-- Inclusion with codomain the specified single covered block of the Levi. -/
def adelicToBlock (i : Fin B.length) : (X i).adelicPower →* coveredBlock (P C) B i :=
  let f := (C.adelicBlockInclusion B X hr i).codRestrict (coveredLevi (P C) B) fun x =>
    ⟨Pi.mulSingle i ((P (X i)) x.val), (C.adelicBlockInclusion_projection B X hr i x).symm⟩
  f.codRestrict _ fun x => (mem_coveredBlock_iff _).mpr
    ⟨_,(C.adelicBlockInclusion_projection B X hr i x).symm⟩

@[simp] theorem adelicToBlock_projection (i : Fin B.length) (x : (X i).adelicPower) :
    coveredBlockProjection (P C) B i (C.adelicToBlock B X hr i x) = (P (X i)) x.val := by
  apply blockShapeSingleEmbedding_injective B (Adeles K) i
  exact (blockShapeSingleEmbedding_coveredBlockProjection _).trans
    (C.adelicBlockInclusion_projection B X hr i x)

/-- The homomorphism between the two realizations over idelic determinant powers. -/
def idelePowerToBlock (i : Fin B.length) : (X i).idelePower →* coveredBlockPowerSubgroup (P C) B n i :=
  ((C.adelicToBlock B X hr i).comp (Subgroup.inclusion (X i).idelePower_le_adelicPower)).codRestrict _
    fun x => by
      change determinant (coveredBlockProjection (P C) B i (C.adelicToBlock B X hr i _)) ∈
        (powMonoidHom (α := Ideles K) n).range
      rw [adelicToBlock_projection]
      exact x.property

@[simp] theorem idelePowerToBlock_val (i : Fin B.length) (x : (X i).idelePower) :
    (C.idelePowerToBlock B X hr i x).val.val.val =
      C.adelicBlockInclusion B X hr i (Subgroup.inclusion (X i).idelePower_le_adelicPower x) := rfl

theorem inl_mem_idelePower (a : rootsOfUnity n K) : inl (E C) a ∈ C.idelePower := by
  change ∃ b : Ideles K, b ^ n = determinant ((P C) (inl (E C) a))
  exact ⟨1,by rw [kpNumberFieldAdelicProjection_inl,map_one,one_pow]⟩

theorem idelePowerToBlock_bijective (i : Fin B.length) :
    Function.Bijective (C.idelePowerToBlock B X hr i) := by
  constructor
  · intro x y h
    have he := congrArg (fun z : coveredBlockPowerSubgroup (P C) B n i => z.val.val.val) h
    exact Subgroup.inclusion_injective (X i).idelePower_le_adelicPower
      (C.adelicBlockInclusion_injective B X hr i he)
  intro y
  obtain ⟨x,hx⟩ := kpNumberFieldAdelicProjection_surjective (X i).datum
    (coveredBlockProjection (P C) B i y.val)
  have hxp : x ∈ (X i).idelePower := by
    change determinant ((P (X i)) x) ∈ (powMonoidHom (α := Ideles K) n).range
    rw [hx]
    exact y.property
  let z : (X i).idelePower := ⟨x,hxp⟩
  let f := C.idelePowerToBlock B X hr i
  let t := y.val.val.val * (f z).val.val.val⁻¹
  have ht : (P C) t = 1 := by
    dsimp only [t,f]
    rw [map_mul,map_inv,idelePowerToBlock_val,adelicBlockInclusion_projection]
    change _ * (blockShapeSingleEmbedding B (Adeles K) i ((P (X i)) x))⁻¹ = 1
    rw [hx,blockShapeSingleEmbedding_coveredBlockProjection,mul_inv_cancel]
  let a : (X i).idelePower := ⟨inl (E (X i)) t.left,(X i).inl_mem_idelePower _⟩
  have ha : (f a).val.val.val = t :=
    (C.adelicBlockInclusion_inl B X hr i t.left).trans
      ((kpNumberFieldAdelicProjection_eq_one_iff C.datum t).mp ht).symm
  refine ⟨a * z,?_⟩
  rw [map_mul]
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change (f a).val.val.val * (f z).val.val.val = _
  rw [ha]
  exact inv_mul_cancel_right _ _

/-- On idelic determinant powers the lower-rank adelic cover is isomorphic
to the corresponding covered block inside the ambient Levi. -/
def idelePowerBlockEquiv (i : Fin B.length) : (X i).idelePower ≃* coveredBlockPowerSubgroup (P C) B n i :=
  MulEquiv.ofBijective _ (C.idelePowerToBlock_bijective B X hr i)

@[simp] theorem idelePowerBlockEquiv_projection (i : Fin B.length) (x : (X i).idelePower) :
    coveredBlockProjection (P C) B i (C.idelePowerBlockEquiv B X hr i x).val = (P (X i)) x.val :=
  C.adelicToBlock_projection B X hr i (Subgroup.inclusion (X i).idelePower_le_adelicPower x)

@[simp] theorem idelePowerBlockEquiv_inl (i : Fin B.length) (a : rootsOfUnity n K) :
    (C.idelePowerBlockEquiv B X hr i ⟨inl (E (X i)) a,(X i).inl_mem_idelePower a⟩).val =
      coveredBlockCoefficient (P C) B (inl (E C)) (kpNumberFieldAdelicProjection_inl C.datum) i a :=
  Subtype.ext (Subtype.ext (C.adelicBlockInclusion_inl B X hr i a))

theorem rationalLift_mem_idelePower (x : determinantPowerSubgroup n r K) :
    C.rationalLift x.val ∈ C.idelePower := by
  obtain ⟨a,ha⟩ := (mem_determinantPowerSubgroup _ _ _).mp x.property
  change ∃ b : Ideles K, b ^ n = determinant ((P C) (C.rationalLift x.val))
  rw [WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor]
  change ∃ b : Ideles K, b ^ n = determinant (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) x.val)
  rw [Matrix.GeneralLinearGroup.map_det,← ha,map_pow]
  exact ⟨_,rfl⟩

theorem idelePowerBlockEquiv_rationalLift (i : Fin B.length) (x : determinantPowerSubgroup n (B.size i) K)
    (hs : (P C).comp C.rationalLift = AdelicGL.rational K r) :
    (C.idelePowerBlockEquiv B X hr i
      ⟨(X i).rationalLift x.val,(X i).rationalLift_mem_idelePower x⟩).val =
      coveredBlockRationalLift (P C) B C.rationalLift hs i x.val :=
  Subtype.ext (Subtype.ext (C.adelicBlockInclusion_rationalPowerLift B X hr i x))

end Langlands.KazhdanPatterson.KPTraceCoverData
