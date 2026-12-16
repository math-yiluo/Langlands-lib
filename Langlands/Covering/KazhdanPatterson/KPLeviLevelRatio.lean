import Langlands.Covering.KazhdanPatterson.KPLeviSplitLevel
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation

/-! # Central ratios of compact Levi power tuples -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape upperUnipotent)
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (projection projection_surjective inl)
open ProductDetection (powerBlockHom)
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
local notation "O" => FML.ringOfIntegers F
variable (B)
local notation "Θ" => kpParabolicTriple σ D hn B

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- Coefficient of an element over the base subgroup relative to its split lift. -/
def kpLevelRatio (D : LocalSplitData (projection σ)) (x : σ.Extension)
    (hx : projection σ x ∈ D.base) : rootsOfUnity n F := x.left / (D.lift ⟨_,hx⟩).left

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem kpLevelRatio_mul_lift (D : LocalSplitData (projection σ)) (x : σ.Extension)
    (hx : projection σ x ∈ D.base) : inl σ (kpLevelRatio D x hx) * D.lift ⟨_,hx⟩ = x := by
  apply NormalizedTwoCocycle.Extension.ext
  · change kpLevelRatio D x hx * (D.lift ⟨_,hx⟩).left * σ (1,(D.lift ⟨_,hx⟩).right) = x.left
    simp [kpLevelRatio]
  · change 1 * projection σ (D.lift ⟨_,hx⟩) = _
    rw [one_mul,D.projects]; rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpRadicalSection_as_upper (B : BlockShape r) (u : B.unipotentSubgroup F) :
    kpRadicalSection σ hn B u = kpUpperUnipotentLift σ hn
      ⟨u.val,B.unipotentSubgroup_le_upperUnipotent u.property⟩ :=
  blockUnipotentSplitting_apply hn (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) B u

/-- The canonical radical splitting of any standard parabolic agrees with
the normalized integral splitting on the intersection. -/
theorem kpRadicalSection_mem_lift (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (B : BlockShape r) (u : B.unipotentSubgroup F) (hu : u.val ∈ D.base) :
    kpRadicalSection σ hn B u ∈ D.lift.range := by
  let k : D.base := ⟨u.val,hu⟩
  have hk : D.lift k ∈ (kpRadicalSection σ hn (BlockShape.singletons r)).range :=
    hD.2.2.2 k (B.unipotentSubgroup_le_upperUnipotent u.property)
  obtain ⟨v,hv⟩ := hk
  have he : v.val = u.val := by rw [← projection_kpRadicalSection σ hn _ v,hv,D.projects]
  refine ⟨k,?_⟩
  rw [← hv,kpRadicalSection_as_upper,kpRadicalSection_as_upper]
  exact congrArg (kpUpperUnipotentLift σ hn) (Subtype.ext he)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpLeviProjection_mem_integral (B : BlockShape r) (x : B.parabolic F)
    (hx : x.val ∈ integralSubgroup (Fin r) O) :
    B.leviEmbedding F (B.leviProjection F x) ∈ integralSubgroup (Fin r) O := by
  rw [leviEmbedding_mem_integral_iff]
  intro i
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨fun j k => hx.1 (B.index i j) (B.index i k),?_⟩
  rw [show (B.leviProjection F x i)⁻¹ = B.leviProjection F x⁻¹ i by rw [map_inv]; rfl]
  exact fun j k => hx.2 (B.index i j) (B.index i k)

/-- Levi projection of the split integral level along an arbitrary covered
standard parabolic remains in the split integral level. -/
theorem kpLeviProjection_mem_lift (hD : IsKPNormalizedIntegralSplitData σ D hn) :
    letI := D.topology
    ∀ p : (Θ).P, p.val ∈ D.lift.range → ((Θ).projection p).val ∈ D.lift.range := by
  let := D.topology
  intro p hp
  let g : B.parabolic F := ⟨projection σ p.val,p.property⟩
  have hg : g.val ∈ D.base.toSubgroup := by
    obtain ⟨k,hk⟩ := hp
    change projection σ p.val ∈ D.base
    rw [← hk,D.projects]
    exact k.property
  have hu : (blockUnipotentFactor B g).val ∈ D.base := by
    change _ ∈ D.base.toSubgroup
    rw [hD.1] at hg ⊢
    rw [blockUnipotentFactor_val]
    exact mul_mem hg (inv_mem (kpLeviProjection_mem_integral B g hg))
  rw [(Θ).projection_eq_of_inv_mul_mem p _ (kpRadicalFactor_inv_mul_mem σ D hn B p)]
  exact D.lift.range.mul_mem (D.lift.range.inv_mem (kpRadicalSection_mem_lift hD B _ hu)) hp

variable {B}

/-- For a power tuple whose image is in the split ambient level, its
coordinates are split integral up to central coefficients of product one. -/
theorem IsKPBlockLevelMap.exists_ratios (hφ : IsKPBlockLevelMap d D φ)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn)
    (x : N) (hx : (φ x).val ∈ D.lift.range) :
    ∃ z : Fin B.length → rootsOfUnity n F, (∏ i, z i) = 1 ∧
      ∀ i, ∃ v ∈ (d i).lift.range, x.val i = inl (C i) (z i) * v := by
  have hg : B.leviEmbedding F (πb x.val) ∈ D.base.toSubgroup := by
    rw [← powerBlockHom_projection B hA κ H c σ m hB x,leviEmbedding_coveredLeviBlockProjection]
    obtain ⟨k,hk⟩ := hx
    rw [← hk,D.projects]
    exact k.property
  rw [hD.1,leviEmbedding_mem_integral_iff] at hg
  have hi (i) : projection (C i) (x.val i) ∈ (d i).base := by
    change _ ∈ (d i).base.toSubgroup
    rw [(hd i).1]
    exact hg i
  let y := fun i => (d i).lift ⟨_,hi i⟩
  have he : πb y = πb x.val := funext fun i => (d i).projects ⟨_,hi i⟩
  have hy : y ∈ N := by
    change πb y ∈ (blockPowerQuotientMap B n).ker
    rw [he]
    exact x.property
  have hxy : (φ x).val = (φ ⟨y,hy⟩).val := by
    apply kp_projection_injOn_lift_range D hx (hφ _ fun i => ⟨_,rfl⟩)
    exact congrArg (B.leviEmbedding F) he.symm
  have hleft := congrArg (fun a : σ.Extension => a.left) hxy
  change (∏ i, (x.val i).left) * m.cochain (πb x.val) = (∏ i, (y i).left) * m.cochain (πb y) at hleft
  rw [he] at hleft
  refine ⟨fun i => kpLevelRatio (d i) (x.val i) (hi i),?_,fun i => ⟨y i,⟨_,rfl⟩,
    (kpLevelRatio_mul_lift (d i) _ (hi i)).symm⟩⟩
  unfold kpLevelRatio
  rw [Finset.prod_div_distrib]
  exact div_eq_one.mpr (mul_right_cancel hleft)

end Langlands.KazhdanPatterson
