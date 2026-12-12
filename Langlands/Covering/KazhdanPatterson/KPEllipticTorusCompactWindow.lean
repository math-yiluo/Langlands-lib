import Langlands.BaseChange.EllipticTorusWindowVolume
import Langlands.BaseChange.SplitMatchingQuotient
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.Group.LeftQuotientInversion

/-! # Compact representatives for a lifted elliptic torus modulo the center -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands Set _root_.Topology
open GeneralLinear (scalar scalarToCenter)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (g : GeneralLinear r F)

local notation "L" => Subgroup.comap (projection σ) (glCentralizer g)
local notation "Z" => Subgroup.subgroupOf (Subgroup.center (NormalizedTwoCocycle.Extension σ)) L
local notation "U" => Fˣ ⧸ MonoidHom.range (powMonoidHom (α := Fˣ) n)

/-- Lift a set in the torus after translating it by representatives for the scalar power
classes. -/
def ellipticTorusCompactWindow (K : Set (glCentralizer g)) : Set L :=
  (fun t : L => projection σ t.val) ⁻¹'
    (⋃ q : U, (fun k : glCentralizer g => scalar q.out * k.val) '' K)

/-- The lifts of the finitely many translates of a compact set form a compact set. -/
theorem isCompact_ellipticTorusCompactWindow (D : LocalSplitData (projection σ))
    (hn : (n : F) ≠ 0) {K : Set (glCentralizer g)} (hK : IsCompact K) :
    letI := D.topology
    IsCompact (ellipticTorusCompactWindow σ g K) := by
  let := D.topology
  have : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  have : (powMonoidHom (α := Fˣ) n).range.FiniteIndex :=
    GaloisCohomology.Local.finiteIndex_range_powMonoidHom hn
  have hB : IsCompact (⋃ q : U, (fun k : glCentralizer g => scalar q.out * k.val) '' K) :=
    isCompact_iUnion fun q => hK.image (continuous_const.mul continuous_subtype_val)
  have hL : IsClosed (L : Set σ.Extension) :=
    (isClosed_glCentralizer g).preimage D.continuous_projection
  exact hL.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isProperMap_projection σ D hn).isCompact_preimage hB)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If scalar translates of `K` cover the torus, the window meets every coset of the
center of the ambient cover in the torus preimage. -/
theorem ellipticTorusCompactWindow_meets_central_cosets
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) {K : Set (glCentralizer g)}
    (hK : ∀ x : glCentralizer g, ∃ a : Fˣ, ∃ k ∈ K, x.val = scalar a * k.val)
    (t : L) : ∃ w ∈ ellipticTorusCompactWindow σ g K, ∃ z ∈ Z, t = w * z := by
  obtain ⟨a, k, hk, ht⟩ := hK ⟨projection σ t.val, t.property⟩
  change projection σ t.val = scalar a * k.val at ht
  let q : U := QuotientGroup.mk a
  obtain ⟨b, hb⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  change b ^ n = q.out⁻¹ * a at hb
  have ha : a = q.out * b ^ n := by rw [hb, mul_inv_cancel_left]
  let z : L := ⟨scalarPowerLift σ n b, by
    change projection σ (scalarPowerLift σ n b) ∈ glCentralizer g
    rw [projection_scalarPowerLift]
    exact scalar_mem_glCentralizer g (b ^ n)⟩
  refine ⟨t * z⁻¹, ?_, z, scalarPowerLift_mem_center σ n hA b, by group⟩
  refine mem_iUnion.mpr ⟨q, k, hk, ?_⟩
  change scalar q.out * k.val = projection σ (t.val * (scalarPowerLift σ n b)⁻¹)
  have hcomm : Commute (scalar (b ^ n)) k.val :=
    (Subgroup.mem_center_iff.mp (scalarToCenter (n := r) (b ^ n)).property k.val).symm
  rw [map_mul, map_inv, projection_scalarPowerLift, ht, ha, map_mul,
    mul_assoc (scalar q.out), hcomm.eq]
  group

/-- The lifted centralizer of a regular elliptic element is compact modulo the center
of the ambient cover. -/
theorem compactSpace_ellipticTorusLift_centralQuotient (D : LocalSplitData (projection σ))
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hr : 0 < r) (hg : IsRegularElliptic g) :
    letI := D.topology
    CompactSpace (L ⧸ Z) := by
  let := D.topology
  obtain ⟨K, hK, hrep⟩ := exists_isCompact_scalar_mul_glCentralizer hr g hg
  exact Induction.compactSpace_quotient_of_compact_representatives _
    (isCompact_ellipticTorusCompactWindow σ g D hn hK)
    (ellipticTorusCompactWindow_meets_central_cosets σ g hA hrep)

end Langlands.KazhdanPatterson
