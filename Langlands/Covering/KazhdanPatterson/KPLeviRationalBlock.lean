import Langlands.Covering.KazhdanPatterson.KPLeviAdelicBlock
import Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationProof

/-! # Compatibility of the adelic block inclusion with the rational splitting -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open Covering.BrylinskiDeligne GeneralLinear KTheory NumberField
open GeneralLinear.Iwasawa (diagonalUnits)
open _root_.Matrix.SpecialLinearGroup (toGL)
open NormalizedTwoCocycle.Extension (projection)
open private map_blockShapeSingleEmbedding from Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationProof
attribute [local instance] trivialCoefficientAction

section Generation
variable {K G : Type} [Field K] [Group G] {n r : ℕ}

theorem pow_mem_determinantPowerSubgroup (x : GeneralLinear r K) :
    x ^ n ∈ determinantPowerSubgroup n r K :=
  (mem_determinantPowerSubgroup _ _ _).mpr ⟨determinant x,(map_pow determinant x n).symm⟩

/-- A homomorphism out of the determinant-power subgroup is determined
by its values on powers of matrices in the full group. -/
theorem determinantPowerSubgroup_hom_ext (hn : (n : K) ≠ 0) (hr : 0 < r)
    (f g : determinantPowerSubgroup n r K →* G)
    (he : ∀ x : GeneralLinear r K, f ⟨x ^ n, pow_mem_determinantPowerSubgroup x⟩ =
      g ⟨x ^ n, pow_mem_determinantPowerSubgroup x⟩) : f = g := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let s := (toGL (n := Fin (r+1)) (R := K)).codRestrict (determinantPowerSubgroup n (r+1) K)
    fun x => (mem_determinantPowerSubgroup _ _ _).mpr ⟨1,by
      rw [one_pow]
      exact (show determinant (toGL x) = 1 from Units.ext x.property).symm⟩
  let q := s.comp (typeASteinbergProjection r K)
  have hq : f.comp q = g.comp q := by
    apply SteinbergGroup.hom_ext
    intro α t
    let y := Multiplicative.ofAdd ((n : K)⁻¹ * t)
    have hy : y ^ n = Multiplicative.ofAdd t := by
      change Multiplicative.ofAdd (n • ((n : K)⁻¹ * t)) = _
      rw [nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    change f (q (typeASteinbergRootHom α (Multiplicative.ofAdd t))) =
      g (q (typeASteinbergRootHom α (Multiplicative.ofAdd t)))
    rw [← hy,map_pow,map_pow q]
    exact he (q (typeASteinbergRootHom α y)).val
  apply MonoidHom.ext
  intro x
  obtain ⟨a,ha⟩ := (mem_determinantPowerSubgroup n _ _).mp x.property
  let d : GeneralLinear (r+1) K := diagonalUnits (Pi.mulSingle 0 a)
  have hd : determinant d = a := by
    unfold d
    rw [determinant_diagonalUnits,diagonalDeterminant_apply,Fintype.prod_pi_mulSingle']
  let z : determinantPowerSubgroup n (r+1) K := ⟨d ^ n,pow_mem_determinantPowerSubgroup d⟩
  have hk : determinant (x * z⁻¹).val = 1 := by
    change determinant (x.val * (d ^ n)⁻¹) = 1
    rw [map_mul,map_inv,map_pow,hd,← ha,mul_inv_cancel]
  let k : _root_.Matrix.SpecialLinearGroup (Fin (r+1)) K :=
    ⟨(x * z⁻¹).val.val,congrArg Units.val hk⟩
  obtain ⟨w,hw⟩ := typeASteinbergProjection_surjective r K k
  have hw' : q w = x * z⁻¹ := by
    rw [show q w = s (typeASteinbergProjection r K w) from rfl,hw]
    exact Subtype.ext (Units.ext rfl)
  have h : f (q w) = g (q w) := DFunLike.congr_fun hq w
  rw [hw',map_mul,map_mul,map_inv,map_inv,
    show f z = g z from he d] at h
  exact mul_right_cancel h

end Generation

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "E" X:arg => (KPTraceCoverData.datum X).cocycle
local notation "S" X:arg w:arg => (KPTraceCoverData.datum X).localCocycle w

theorem rationalLift_right_at (x : GeneralLinear r K) (v : NumberFieldPlace K) :
    (C.rationalLift x).right v = Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K v)) x :=
  rfl

/-- The rational splitting on the determinant-power subgroup. -/
def rationalPowerLift : determinantPowerSubgroup n r K →* C.adelicPower :=
  (C.rationalLift.comp (determinantPowerSubgroup n r K).subtype).codRestrict _ fun x v => by
    obtain ⟨a,ha⟩ := (mem_determinantPowerSubgroup n _ _).mp x.property
    change (C.rationalLift x.val).right v ∈ _
    rw [rationalLift_right_at,mem_determinantPowerSubgroup,Matrix.GeneralLinearGroup.map_det,← ha,map_pow]
    exact ⟨_,rfl⟩

theorem pow_mem_adelicPower (x : (E C).Extension) : x ^ n ∈ C.adelicPower := by
  intro v
  change (projection (E C) (x ^ n)) v ∈ _
  rw [map_pow]
  exact pow_mem_determinantPowerSubgroup (x.right v)

variable (B : BlockShape r) (X : ∀ i, KPTraceCoverData hζ (B.size i) c) (hr : 0 < r)

/-- The block map on a power can be computed using any ambient lift of
the embedded projection of the original element. -/
theorem adelicBlockInclusion_pow (i : Fin B.length) (x : (E (X i)).Extension) (y : (E C).Extension)
    (h : ∀ v, y.right v = ambientBlock B i (x.right v)) :
    C.adelicBlockInclusion B X hr i ⟨x ^ n,(X i).pow_mem_adelicPower x⟩ = y ^ n := by
  obtain ⟨a,rfl⟩ := (X i).datum.coverMap_surjective x
  obtain ⟨b,rfl⟩ := C.datum.coverMap_surjective y
  have ha : (X i).datum.coverMap (a ^ n) ∈ (X i).adelicPower := by
    rw [map_pow]
    exact (X i).pow_mem_adelicPower _
  let z : (X i).powerFamilies := ⟨a ^ n,ha⟩
  have hz : (X i).powerCoverMap z =
      ⟨(X i).datum.coverMap a ^ n,(X i).pow_mem_adelicPower _⟩ :=
    Subtype.ext (map_pow (X i).datum.coverMap a n)
  rw [← hz,adelicBlockInclusion_powerCoverMap,← map_pow]
  apply congrArg C.datum.coverMap
  apply RestrictedProduct.ext
  intro v
  change C.placeBlockInclusion v B X hr i (a v ^ n) = b v ^ n
  rw [map_pow]
  exact pow_eq_of_map_eq_of_central_kernel n (projection (S C v)) (S C v).ker_projection_le_center
    ((S C v).ker_projection_pow n coefficient_pow)
    ((C.placeBlockInclusion_right v B X hr i (a v)).trans (h v).symm)

theorem adelicBlockInclusion_rationalPowerLift (i : Fin B.length)
    (x : determinantPowerSubgroup n (B.size i) K) :
    C.adelicBlockInclusion B X hr i ((X i).rationalPowerLift x) =
      C.rationalLift (ambientBlock B i x.val) := by
  let f := (C.adelicBlockInclusion B X hr i).comp (X i).rationalPowerLift
  let g := (C.rationalLift.comp (ambientBlock B i)).comp (determinantPowerSubgroup n (B.size i) K).subtype
  suffices f = g from DFunLike.congr_fun this x
  apply determinantPowerSubgroup_hom_ext (Nat.cast_ne_zero.mpr (NeZero.ne n)) (B.positive i)
  intro z
  have h (v : NumberFieldPlace K) : (C.rationalLift (ambientBlock B i z)).right v =
      ambientBlock B i (((X i).rationalLift z).right v) :=
    map_blockShapeSingleEmbedding (algebraMap K (placeCompletion K v)) B i z
  have he := C.adelicBlockInclusion_pow B X hr i _ _ h
  change C.adelicBlockInclusion B X hr i _ = C.rationalLift (ambientBlock B i (z ^ n))
  rw [map_pow,map_pow,← he]
  exact congrArg _ (Subtype.ext (map_pow (X i).rationalLift z n))

end KPTraceCoverData
end Langlands.KazhdanPatterson
