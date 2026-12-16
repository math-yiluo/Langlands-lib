import Langlands.Covering.KazhdanPatterson.KPLeviDiagonalLifts
import Langlands.Covering.KazhdanPatterson.DeterminantPadding

/-! # Compact scalar correction in the Levi power diagram -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open ProductDetection (powerBlockHom)
open ClosedSemidirect
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {B : BlockShape r}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {hn : (n : F) ≠ 0} {D : LocalSplitData (projection σ)}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F)} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {d : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i))}
  {hB : 0 < B.length}
local notation "C" => twistedBlockCocycle B κ H c
local notation "N" => blockCoverPowerSubgroup B n κ H c
local notation "φ" => powerBlockHom B hA κ H c σ m hB
local notation "πb" => blockCoverProjection B κ H c
set_option quotPrecheck false in
local notation "K" => Subgroup.pi Set.univ (fun i => (d i).lift.range)
set_option quotPrecheck false in
local notation "U" => kpLevelScalars (coveredLeviBlockProjection B σ) (D.lift.range.comap (leviPreimage B σ).subtype)
local notation "S" => kpLevelScalars πb K

/-- Preservation of the split integral level by the map on the common power subgroup. -/
def IsKPBlockLevelMap (d : ∀ i, LocalSplitData (projection (C i)))
    (D : LocalSplitData (projection σ)) (α : N →* leviPreimage B σ) : Prop :=
  ∀ h, (∀ i, h.val i ∈ (d i).lift.range) → (α h).val ∈ D.lift.range

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem kp_projection_injOn_lift_range (D : LocalSplitData (projection σ)) :
    Set.InjOn (projection σ) (D.lift.range : Set σ.Extension) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  rw [D.projects,D.projects] at h
  exact congrArg D.lift (Subtype.ext h)

theorem exists_kpBlockLevelScalar (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn)
    (a : Fin B.length → Fˣ) (ha : ∀ i, a i ∈ FML.unitGroup F) :
    ∃ s : S, πb s.val = B.blockScalarLevi F a := by
  have hk (i) : scalar (a i) ∈ (d i).base := by
    change _ ∈ (d i).base.toSubgroup
    rw [(hd i).1,← diagonalUnits_const_eq_scalar,diagonalUnits_mem_integralSubgroup_iff]
    exact fun _ => ha i
  let s := fun i => (d i).lift ⟨_,hk i⟩
  have he : πb s = B.blockScalarLevi F a := funext fun i => (d i).projects ⟨_,hk i⟩
  refine ⟨⟨s,⟨fun i _ => ⟨_,rfl⟩,?_⟩⟩,he⟩
  change πb s ∈ Subgroup.center _
  rw [he]
  exact B.blockScalarLevi_mem_center F a

/-- Every integral block tuple is a product of an integral power tuple and
integral block scalars, and the scalar correction lifts on both sides. -/
theorem exists_kpCompactCorrection (h1 : KPMezoAssumptionOne n r c)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn)
    (x : ∀ i, (C i).Extension) (hx : ∀ i, x i ∈ (d i).lift.range) :
    ∃ (h : N) (u : U) (s : S), (∀ i, h.val i ∈ (d i).lift.range) ∧ h.val * s.val = x ∧
      projection σ u.val.val = B.leviEmbedding F (πb s.val) := by
  let a := fun i => determinant (πb x i) ^ n.gcdB (B.size i)
  have ha (i) : a i ∈ FML.unitGroup F := by
    apply Subgroup.zpow_mem
    have hxi : πb x i ∈ (d i).base.toSubgroup := by
      change projection (C i) (x i) ∈ (d i).base
      obtain ⟨k,hk⟩ := hx i
      rw [← hk,(d i).projects]
      exact k.property
    rw [(hd i).1] at hxi
    exact (mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup _ hxi)
  obtain ⟨u,hu⟩ := exists_kpLevelScalar B hD a ha
  obtain ⟨s,hs⟩ := exists_kpBlockLevelScalar hd a ha
  have hp : x * s.val⁻¹ ∈ N := by
    change πb (x * s.val⁻¹) ∈ (blockPowerQuotientMap B n).ker
    rw [map_mul,map_inv,hs,mem_blockPowerQuotientMap_ker_iff]
    intro i
    rw [mem_determinantPowerSubgroup]
    refine ⟨determinant (πb x i) ^ n.gcdA (B.size i),?_⟩
    change _ = determinant (πb x i * (scalar (a i))⁻¹)
    rw [map_mul,map_inv,determinant_scalar_eq_pow]
    exact IsKPLeviPowerMap.correction (IsKPLeviPowerMap.coprime h1 i) _
  refine ⟨⟨_,hp⟩,u,s,?_,inv_mul_cancel_right _ _,?_⟩
  · exact fun i => (d i).lift.range.mul_mem (hx i) ((d i).lift.range.inv_mem (s.property.1 i trivial))
  · rw [hs,leviEmbedding_scalar_diagonal,hu]

variable (hκ : ∀ (i : Fin B.length) (t v : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
local notation "Δ" => kpInducingDiagram hn D m hA d hB hκ hskew
local notation "Θ" => kpParabolicTriple σ D hn B

/-- Lift an arbitrary split compact tuple to a pair with compact ambient
component, weight one and the specified ambient block projection. -/
theorem IsKPBlockLevelMap.lift_compact_tuple (hφ : IsKPBlockLevelMap d D φ)
    (h1 : KPMezoAssumptionOne n r c) (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn)
    (x : ∀ i, (C i).Extension) (hx : ∀ i, x i ∈ (d i).lift.range) :
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI := D.topology
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∃ p, (Δ).presentation.j p ∈ D.lift.range ∧ (Δ).presentation.w p = 1 ∧
      projection σ ((Δ).presentation.j p) = B.leviEmbedding F (πb x) ∧
      ∀ i, (Δ).presentation.b i p = x i := by
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  let := D.topology
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  obtain ⟨h,u,s,hh,he,hu⟩ := exists_kpCompactCorrection h1 hD hd x hx
  let y : (Θ).M := φ h * u.val
  have hy : y.val ∈ D.lift.range := D.lift.range.mul_mem (hφ h hh) u.property.1
  obtain ⟨p,hp,hw,hb⟩ := (Δ).lift ((Θ).sectionM y) h u s ((Θ).projection_sectionM y)
  rw [(Θ).projection_sectionM] at hw
  refine ⟨p,?_,hw.trans (halfModulus_eq_one_of_mem_compactOpen (T := Θ) (m := y)
    (kpLiftOpenSubgroup σ D) hD.compact_open.1 hy),?_,?_⟩
  · rw [hp]; exact hy
  · rw [hp,← he,map_mul,map_mul]
    change projection σ ((φ h).val * u.val.val) = _
    rw [map_mul,hu,← powerBlockHom_projection B hA κ H c σ m hB h,
      leviEmbedding_coveredLeviBlockProjection]
  · exact fun i => (hb i).trans (congrFun he i)

end Langlands.KazhdanPatterson
