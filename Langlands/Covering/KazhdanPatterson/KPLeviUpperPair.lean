import Langlands.Covering.KazhdanPatterson.KPLeviModelLevel
import Langlands.Covering.KazhdanPatterson.KPChamberDiscriminant

/-! # Simultaneous upper unipotent lifts in the inducing diagram -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson
open GeneralLinear ClosedSemidirect
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open ProductDetection (powerBlockHom)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r n : ℕ} (B : BlockShape r)

/-- Diagonal blocks of a unitriangular matrix as unitriangular matrices. -/
def kpUpperBlockTuple (v : upperUnipotent r F) : ∀ i, upperUnipotent (B.size i) F := fun i =>
  ⟨B.leviProjection F ⟨v.val,B.mem_parabolic_of_isUpperTriangular _ v.property.1⟩ i,by
    constructor
    · intro a b hba
      rw [B.leviProjection_apply]
      exact v.property.1 (Geometric.index_strictMono B i hba)
    · intro a
      rw [B.leviProjection_apply]
      exact v.property.2 (B.index i a)⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {hn : (n : F) ≠ 0} {D : LocalSplitData (projection σ)}
local notation "Θ" => kpParabolicTriple σ D hn B

theorem kpLeviProjection_project :
    letI := D.topology
    ∀ p : (Θ).P, projection σ ((Θ).projection p).val =
      B.leviEmbedding F (B.leviProjection F ⟨projection σ p.val,p.property⟩) := by
  let := D.topology
  intro p
  rw [(Θ).projection_eq_of_inv_mul_mem p _ (kpRadicalFactor_inv_mul_mem σ D hn B p)]
  change projection σ ((kpRadicalSection σ hn B
    (blockUnipotentFactor B ⟨projection σ p, p.property⟩))⁻¹ * p) = _
  rw [map_mul,map_inv,projection_kpRadicalSection,blockUnipotentFactor_val,mul_inv_rev,inv_inv]
  change _ * (projection σ p)⁻¹ * projection σ p = _
  rw [inv_mul_cancel_right]
  rfl

theorem kpLeviHalfModulus_eq (y : B.Levi F) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    ∀ x : (Θ).M, projection σ x.val = B.leviEmbedding F y →
      (Θ).halfModulus x = (LocalFieldData.ofInstances F).leviHalfModulus B y := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  intro x hx
  apply Units.ext
  erw [(Θ).halfModulus_apply, (LocalFieldData.ofInstances F).leviHalfModulus_apply,
    kpParabolicTriple_modulus B σ D hn x y hx]

variable {B}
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
variable (hκ : ∀ (i : Fin B.length) (t v : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
local notation "Δ" => kpInducingDiagram hn D m hA d hB hκ hskew

/-- Powering a simultaneous pair above a unipotent root removes all ambiguity
in its central coordinate. -/
theorem kpInducingDiagram_upper (u : upperUnipotent r F) :
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI := D.topology
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∃ p, (Δ).presentation.j p = kpUpperUnipotentLift σ hn u ∧ (Δ).presentation.w p = 1 ∧
      ∀ i, (Δ).presentation.b i p ∈ (kpUpperUnipotentLift (C i) hn).range := by
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  let := D.topology
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let v := upperUnipotentPowerRoot n u
  let w := kpUpperBlockTuple B v
  let y : B.Levi F := fun i => (w i).val
  let x (i : Fin B.length) := kpUpperUnipotentLift (C i) hn (w i)
  have hx : πb x = y := funext fun i => projection_kpUpperUnipotentLift (C i) hn (w i)
  have hy (i : Fin B.length) : determinant (y i) = 1 :=
    determinant_eq_one_of_mem_upperUnipotent (w i).property
  have hN : x ∈ N := by
    change πb x ∈ (blockPowerQuotientMap B n).ker
    rw [hx,mem_blockPowerQuotientMap_ker_iff]
    exact fun i => (mem_determinantPowerSubgroup _ _ _).mpr ⟨1,(one_pow _).trans (hy i).symm⟩
  let a : N := ⟨x,hN⟩
  let p : (Θ).P := ⟨kpUpperUnipotentLift σ hn v,by
    change projection σ (kpUpperUnipotentLift σ hn v) ∈ B.parabolic F
    rw [projection_kpUpperUnipotentLift]
    exact B.mem_parabolic_of_isUpperTriangular _ v.property.1⟩
  have hp : projection σ ((Θ).projection p).val = B.leviEmbedding F y := by
    rw [kpLeviProjection_project]
    apply congrArg (B.leviEmbedding F)
    exact congrArg (B.leviProjection F) (Subtype.ext (projection_kpUpperUnipotentLift σ hn v))
  have he : projection σ ((Θ).projection p).val = projection σ (φ a).val := by
    rw [hp,← leviEmbedding_coveredLeviBlockProjection, powerBlockHom_projection]
    exact congrArg (B.leviEmbedding F) hx.symm
  have hw : (Θ).halfModulus ((Θ).projection p) = 1 := by
    let L := LocalFieldData.ofInstances F
    rw [kpLeviHalfModulus_eq B (D := D) (hn := hn) y _ hp,L.leviHalfModulus_eq_one]
    apply L.normOneLevi_le_ker_leviModulus B
    rw [L.mem_normOneLevi]
    intro i
    change L.normalizedAbsUnits (determinant (y i)) = 1
    rw [hy,map_one]
  have hpow : (Θ).projection (p ^ n) = (Δ).α (a ^ n) * (1 : (Δ).U).val := by
    rw [map_pow,map_pow,Subgroup.coe_one,mul_one]
    exact Subtype.ext (pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n hA) he)
  obtain ⟨q,hq,hwq,hb⟩ := (Δ).lift (p ^ n) (a ^ n) 1 1 hpow
  refine ⟨q,?_,?_,?_⟩
  · rw [hq,Subgroup.coe_pow]
    change kpUpperUnipotentLift σ hn v ^ n = _
    rw [← map_pow,upperUnipotentPowerRoot_pow n hn u]
  · rw [hwq,map_pow,map_pow,hw,one_pow]
  · intro i
    rw [hb,Subgroup.coe_one,mul_one]
    refine ⟨w i ^ n,?_⟩
    rw [map_pow]
    exact (Pi.pow_apply x n i).symm

end Langlands.KazhdanPatterson
