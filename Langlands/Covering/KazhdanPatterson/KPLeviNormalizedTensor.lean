import Langlands.Covering.KazhdanPatterson.KPLeviInducedPresentation
import Langlands.Covering.KazhdanPatterson.KPIntegralIwasawa
import Langlands.Covering.KazhdanPatterson.KPOppositeFixedDimensionProof

/-! # Weighted tensor evaluation for normalized induction on a covered standard parabolic -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open ProductDetection (powerBlockHom)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n] {B : BlockShape r}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {hn : (n : F) ≠ 0} {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F)} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {d : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i))}
  {hB : 0 < B.length}
  {π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (d i).topology
    GenuineSmoothRep.{0,0,0} (inl (twistedBlockCocycle B κ H c i)) ε}
  {ω : Subgroup.center σ.Extension →* ℂˣ}
  {τ : letI := D.topology
    GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion B σ) ε}

local notation "C" => twistedBlockCocycle B κ H c
local notation "N" => blockCoverPowerSubgroup B n κ H c
local notation "φ" => powerBlockHom B hA κ H c σ m hB
local notation "Product" => IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA d hB π ω τ

omit [NeZero n] in
/-- The Iwasawa decomposition with the given lift of the integral subgroup,
for any standard block parabolic. -/
theorem exists_kpParabolic_mul_lift (B : BlockShape r)
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (g : σ.Extension) :
    letI := D.topology
    ∃ p : (kpParabolicTriple σ D hn B).P, ∃ k : kpLiftOpenSubgroup σ D,
      g = (p : σ.Extension) * k := by
  let := D.topology
  obtain ⟨p,hp,k,hk,hg⟩ := B.exists_parabolic_mul_integralRange (projection σ g)
  have hkD : k ∈ D.base := by
    change k ∈ D.base.toSubgroup
    rw [hD.1]
    obtain ⟨a,rfl⟩ := hk
    refine ⟨fun i j => ?_,fun i j => ?_⟩
    · exact (a.val i j).property
    · rw [← map_inv]
      exact (a⁻¹.val i j).property
  refine ⟨⟨g * (D.lift ⟨k,hkD⟩)⁻¹,?_⟩,⟨D.lift ⟨k,hkD⟩,⟨_,rfl⟩⟩,(inv_mul_cancel_right _ _).symm⟩
  change projection σ (g * (D.lift ⟨k,hkD⟩)⁻¹) ∈ B.parabolic F
  rw [map_mul,map_inv,D.projects,hg,mul_inv_cancel_right]
  exact hp

variable (D hn m hA d hB)
  (hκ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)

/-- Common determinant-power lifts and the scalar parts of the two integral levels. -/
def kpInducingDiagram :
    letI := D.topology
    KPLeviDiagram (kpParabolicTriple σ D hn B) N (fun i => (C i).Extension) := by
  letI := D.topology
  have ha := ambient_isKPLeviPowerMap B hn hA κ H c σ m hB hκ hskew
  have hb := block_isKPLeviPowerMap B hn hA κ H c hκ hskew
  exact {
    α := φ
    β := (N).subtype
    U := kpLevelScalars (coveredLeviBlockProjection B σ)
      (D.lift.range.comap (leviPreimage B σ).subtype)
    S := kpLevelScalars (blockCoverProjection B κ H c)
      (Subgroup.pi Set.univ fun i => (d i).lift.range)
    left := fun u => ha.2.2 u.val u.property.2
    right := fun s => hb.2.2 s.val s.property.2 }

variable {D hn m hA d hB}

/-- A spherical vector surviving in the normalized induction of a genuine
metaplectic tensor product has a nonzero weighted tensor evaluation. -/
theorem IsGenuineMetaplecticTensorProduct.hasTensorMap_of_normalizedInduction
    (ht : Product) (h1 : KPMezoAssumptionOne n r c)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ξ : Representation ℂ σ.Extension V) (x : V) (hxK : x ∈ fixedVectors ξ D.lift.range) :
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI := D.topology
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
    (∀ i, (π i).obj.IsIrreducible) →
    (∀ i, ∃ y, y ≠ 0 ∧ y ∈ fixedVectors (π i).obj.representation (d i).lift.range) →
    ∀ j : ξ.IntertwiningMap (((kpNormalizedInduction σ D hn ε B).obj τ).obj.representation),
      j x ≠ 0 → (kpInducingDiagram hn D m hA d hB hκ hskew).presentation.HasTensorMap
        ξ (fun i => (π i).obj.representation) x := by
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let := D.topology
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
  intro hπ hy j hx
  let Δ := kpInducingDiagram hn D m hA d hB hκ hskew
  obtain ⟨E,hE,he,hK⟩ := Δ.exists_evaluation τ.obj (kpLiftOpenSubgroup σ D) hD.compact_open.1
    (exists_kpParabolic_mul_lift B hD) j x hx hxK
  exact ht.hasTensorMap h1 hκ hskew Δ.presentation Δ.levi
    (D.lift.range.comap (leviPreimage B σ).subtype) (fun i => (d i).lift.range)
    Δ.factorization ξ x ((kpParabolicTriple σ D hn B).closed_M.isClosedEmbedding_subtypeVal.isCompact_preimage
      hD.compact_open.1) (fun i => (hd i).compact_open.1) hπ hy E hE he hK

end Langlands.KazhdanPatterson
