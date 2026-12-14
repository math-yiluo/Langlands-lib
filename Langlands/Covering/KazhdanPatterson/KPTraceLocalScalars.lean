import Langlands.LocalField.SmallUnitRoots
import Langlands.Analysis.CompactKernelHaarLpProof
import Langlands.BaseChange.CentralScalarTranslation
import Langlands.BaseChange.EllipticConjugationCompactness
import Langlands.JacquetLanglands.DivisionMatching

/-! # Local scalar bounds and avoidance of singular conjugacy classes -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter _root_.Topology JacquetLanglands BaseChange
open GeneralLinear (scalar determinant determinantContinuous)
open scoped Pointwise

variable {F : Type} [Field F] {r : ℕ}
local notation "G" => GeneralLinear r F

/-- The determinant constraint on a scalar taking a conjugate of an element
of `U` into `V`. -/
def kpTraceScalarBound (U V : Set G) : Set Fˣ :=
  (fun a : Fˣ => a ^ r) ⁻¹' ((determinant '' V) / (determinant '' U))

theorem kpTraceScalarBound_mem {U V : Set G} {x : G} (hx : x ∈ U) (g : G) {a : Fˣ}
    (hy : scalar a * (g⁻¹ * x * g) ∈ V) : a ∈ kpTraceScalarBound U V := by
  refine ⟨_, ⟨_, hy, rfl⟩, _, ⟨_, hx, rfl⟩, ?_⟩
  have he : determinant (scalar a : G) = a ^ r := by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  rw [map_mul, he, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  exact mul_div_cancel_right _ _

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

theorem kpTrace_isProperMap_pow (hr : 0 < r) : IsProperMap (fun a : Fˣ => a ^ r) := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.units_locallyCompactSpace F
  let p : Fˣ →* Fˣ := powMonoidHom r
  obtain ⟨hk, ho⟩ := LocalField.powerMapProperties_units_field F hr.ne'
  have he : IsOpenMap p := ho
  have hopen : IsOpen (p.range : Set Fˣ) := he.isOpen_range
  let : LocallyCompactSpace p.range := hopen.locallyCompactSpace
  let q : Fˣ →ₜ* p.range := ⟨p.rangeRestrict, (continuous_pow r).subtype_mk _⟩
  have hker : IsCompact (q.ker : Set Fˣ) := by
    have heq : (q.ker : Set Fˣ) = {a : Fˣ | a ^ r = 1} := by
      ext a
      rw [SetLike.mem_coe, MonoidHom.mem_ker, Subtype.ext_iff]
      rfl
    rw [heq]
    exact (Set.finite_coe_iff.mp hk).isCompact
  have hq := compactKernelProperMap Fˣ p.range q p.rangeRestrict_surjective (he.subtype_mk _) hker
  exact (p.range.isClosed_of_isOpen hopen).isClosedEmbedding_subtypeVal.isProperMap.comp hq

theorem isCompact_kpTraceScalarBound (hr : 0 < r) {U V : Set G} (hU : IsCompact U) (hV : IsCompact V) :
    IsCompact (kpTraceScalarBound U V) := by
  have hc : Continuous (determinant (n := r) (R := F)) := determinantContinuous.continuous
  apply (kpTrace_isProperMap_pow hr).isCompact_preimage
  change IsCompact (Set.image2 (fun a b : Fˣ => a / b) (determinant '' V) (determinant '' U))
  rw [← Set.image_prod]
  exact ((hV.image hc).prod (hU.image hc)).image (continuous_fst.div' continuous_snd)

/-- A compact regular support avoids every scalar translate of every conjugate
of every element sufficiently close to a given singular element. -/
theorem kpTrace_avoid_singular (hr : 0 < r) {V : Set G} (hV : IsCompact V)
    (hreg : ∀ y ∈ V, IsRegularSemisimple y) (x : G) (hx : ¬ IsRegularSemisimple x) :
    ∀ᶠ y in 𝓝 x, ∀ (a : Fˣ) (g : G), scalar a * (g⁻¹ * y * g) ∉ V := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  obtain ⟨U, hU, hmem⟩ := exists_compact_mem_nhds x
  let B := kpTraceScalarBound U V
  have hB := isCompact_kpTraceScalarBound hr hU hV
  let χ : G → ℕ → F := fun g k => g.val.charpoly.coeff k
  have hχ : Continuous χ := continuous_pi fun k => continuous_generalLinear_charpoly_coeff F r k
  let t : Fˣ × G → G := fun z => scalar z.1⁻¹ * z.2
  have ht : Continuous t := (GeneralLinear.scalarContinuous.continuous.comp continuous_fst.inv).mul continuous_snd
  have hclosed : IsClosed ((χ ∘ t) '' (B ×ˢ V)) := ((hB.prod hV).image (hχ.comp ht)).isClosed
  have hnot : χ x ∉ (χ ∘ t) '' (B ×ˢ V) := by
    rintro ⟨z, hz, he⟩
    have heq : (t z).val.charpoly = x.val.charpoly := Polynomial.ext fun k => congrFun he k
    have hr' : IsRegularSemisimple (t z) := isRegularSemisimple_scalar_mul (hreg _ hz.2) _
    exact hx (heq ▸ (show (t z).val.charpoly.Separable from hr') : x.val.charpoly.Separable)
  filter_upwards [hmem, hχ.continuousAt (hclosed.isOpen_compl.mem_nhds hnot)] with y hy hy' a g h
  apply hy'
  refine ⟨(a, _), ⟨kpTraceScalarBound_mem hy g h, h⟩, ?_⟩
  change χ (scalar a⁻¹ * (scalar a * (g⁻¹ * y * g))) = χ y
  rw [map_inv, inv_mul_cancel_left]
  funext k
  exact congrArg (fun p : Polynomial F => p.coeff k) (JacquetLanglands.charpoly_conj g y)

end Langlands.KazhdanPatterson
