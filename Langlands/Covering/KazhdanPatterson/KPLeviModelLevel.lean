import Langlands.Covering.KazhdanPatterson.KPLeviLevelRatio
import Langlands.Covering.KazhdanPatterson.KPSphericalModelRealization
import Langlands.Covering.KazhdanPatterson.KPSphericalBasisNormalization

/-! # Spherical models for a split Levi presentation -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel Conductor ClosedSemidirect
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open ProductDetection (powerBlockHom)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n k : ℕ} {hn : (n : F) ≠ 0}
  {ϖ : Fˣ} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

section Model
variable {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}

/-- The data of the spherical model used in the parabolic comparison. -/
structure CoverSphericalModel.IsKPSplitModel
    (M : CoverSphericalModel (valuation F) r σ.Extension (Subgroup.center σ.Extension))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ϖ : Fˣ) : Prop where
  degree : M.n = n
  uniformizer : M.ϖ = ϖ
  proj : M.proj = projection σ
  center : M.ζ = (Subgroup.center σ.Extension).subtype
  genuine : ∀ a, M.χ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a
  level : M.κ.range = D.lift.range
  upper : M.nU = kpUpperUnipotentLift σ hn
  power : ∀ b, M.t b = sectionMap σ (diagonalUnits
    ((fun i => ϖ ^ (Multiplicative.toAdd b) i : Fin (r+1) → Fˣ) ^ n))

variable [NeZero n]
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (χt : Subgroup.center σ.Extension →* ℂˣ)
  (hε : ∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
  (hunr : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → χt z = 1)

theorem kpCoverSphericalModel_isKPSplitModel :
    (kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr).IsKPSplitModel D hn ε ϖ :=
  ⟨rfl,rfl,rfl,rfl,hε,range_kpSphericalIntegralLift hD,rfl,fun _ => rfl⟩

end Model

section Ratios
variable {B : BlockShape r}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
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
local notation "Θ" => kpParabolicTriple σ D hn B

theorem IsKPBlockLevelMap.level_ratios (hφ : IsKPBlockLevelMap d D φ)
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn) :
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI := D.topology
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∀ p, (Δ).presentation.j p ∈ D.lift.range → (Δ).presentation.w p = 1 ∧
      ∃ z : Fin B.length → rootsOfUnity n F, (∏ i, z i) = 1 ∧
        ∀ i, ∃ v ∈ (d i).lift.range, (Δ).presentation.b i p = inl (C i) (z i) * v := by
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  let := D.topology
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro p hp
  have hl : ((Δ).levi p).val ∈ D.lift.range := kpLeviProjection_mem_lift B hD ((Δ).parabolic p) hp
  refine ⟨halfModulus_eq_one_of_mem_compactOpen (T := Θ) (m := (Δ).levi p)
    (kpLiftOpenSubgroup σ D) hD.compact_open.1 hl,?_⟩
  obtain ⟨x,u,s,he,hb⟩ := (Δ).factorization p
  have hx : (φ x).val ∈ D.lift.range := by
    have hval : ((Δ).levi p).val = (φ x).val * u.val.val := congrArg Subtype.val he
    rw [← mul_inv_eq_of_eq_mul hval]
    exact mul_mem hl (inv_mem u.property.1)
  obtain ⟨z,hz,hv⟩ := hφ.exists_ratios hD hd x hx
  refine ⟨z,hz,fun i => ?_⟩
  obtain ⟨v,hv',he'⟩ := hv i
  refine ⟨v * s.val i,mul_mem hv' (s.property.1 i (Set.mem_univ _)),?_⟩
  exact (congrFun hb i).trans (show x.val i * s.val i = _ by rw [he',mul_assoc])

end Ratios

section Compact

variable {G Z P : Type} [Group G] [Group Z] [Group P] {l : Fin k → ℕ} {B C : Fin k → Type}
  [∀ i, Group (B i)] [∀ i, Group (C i)]

/-- The three integral conditions in `KPLeviPresentation.Compatible`. -/
def KPLeviPresentation.CompatibleAtLevel (J : KPLeviPresentation G B P)
    (M : CoverSphericalModel (valuation F) r G Z)
    (N : ∀ i, CoverSphericalModel (valuation F) (l i) (B i) (C i)) : Prop :=
  (∀ p, J.j p ∈ M.κ.range → ∃ z : ∀ i, C i,
    J.w p * ∏ i, (N i).χ (z i) = 1 ∧
    ∀ i, ∃ v : (N i).κ.range, J.b i p = (N i).ζ (z i) * v.val) ∧
  (∀ i (u : (N i).κ.range), ∃ p, J.j p ∈ M.κ.range ∧ J.w p = 1 ∧
    J.b i p = u.val ∧ ∀ l, l ≠ i → J.b l p = 1) ∧
  (∀ (a : Fin (r+1) → Fˣ) (ha : diagonalUnits a ∈ integralSubgroup (valuation F).integer r),
    ∃ p, J.j p = M.κ ⟨_,ha⟩ ∧ J.w p = 1 ∧
    ∀ i, ∃ (t : Fin (l i+1) → Fˣ) (ht : diagonalUnits t ∈ integralSubgroup
      (valuation F).integer (l i)), J.b i p = (N i).κ ⟨_,ht⟩)

end Compact

variable {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
local notation "B" => kpLeviShape l hs
variable {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (l i + 1) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {m : NormalizedTwoCocycle.MapData (blockLeviCocycle (kpLeviShape l hs) κ H c) σ (MonoidHom.id _)
    (((kpLeviShape l hs)).leviEmbedding F)} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {d : ∀ i, LocalSplitData (projection (twistedBlockCocycle (kpLeviShape l hs) κ H c i))}
  {hB : 0 < k}
local notation "C" => twistedBlockCocycle B κ H c
local notation "φ" => powerBlockHom B hA κ H c σ m hB
local notation "πb" => blockCoverProjection B κ H c
variable (hκ : ∀ (i : Fin k) (t v : Fin (l i + 1) → Fˣ),
    twistedBlockCocycle (kpLeviShape l hs) κ H c i (diagonalUnits t,diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  {M : CoverSphericalModel (valuation F) r σ.Extension (Subgroup.center σ.Extension)}
  {N : ∀ i, CoverSphericalModel (valuation F) (l i) (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension (Subgroup.center (twistedBlockCocycle (kpLeviShape l hs) κ H c i).Extension)}
local notation "Δ" => kpInducingDiagram hn D m hA d hB hκ hskew

theorem IsKPBlockLevelMap.compatibleAtLevel (hφ : IsKPBlockLevelMap d D φ)
    (h1 : KPMezoAssumptionOne n (r+1) c) (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (hd : ∀ i, IsKPNormalizedIntegralSplitData (C i) (d i) hn)
    (hM : M.IsKPSplitModel D hn ε ϖ) (hN : ∀ i, (N i).IsKPSplitModel (d i) hn ε ϖ) :
    letI : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI := D.topology
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    (Δ).presentation.CompatibleAtLevel M N := by
  let : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  let := D.topology
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [hM.level] at hp
    obtain ⟨hw,z,hz,hv⟩ := hφ.level_ratios hκ hskew hD hd p hp
    refine ⟨fun i => ⟨inl (C i) (z i),(C i).inl_mem_center _⟩,?_,?_⟩
    · simp only [hw,one_mul,(hN _).genuine]
      rw [← map_prod,hz,map_one]
    · intro i
      obtain ⟨v,hv',he⟩ := hv i
      rw [← (hN i).level] at hv'
      refine ⟨⟨v,hv'⟩,?_⟩
      rw [(hN i).center]; exact he
  · intro i u
    let x : ∀ j, (C j).Extension := Pi.mulSingle i u.val
    have hx (j : Fin k) : x j ∈ (d j).lift.range := by
      by_cases he : j = i
      · subst j; rw [show x i = u.val from Pi.mulSingle_eq_same ..,← (hN i).level]; exact u.property
      · rw [show x j = 1 from Pi.mulSingle_eq_of_ne he _]; exact one_mem _
    obtain ⟨p,hp,hw,_,hb⟩ := hφ.lift_compact_tuple hκ hskew h1 hD hd x hx
    rw [← hM.level] at hp
    exact ⟨p,hp,hw,(hb i).trans (Pi.mulSingle_eq_same ..),
      fun j hj => (hb j).trans (Pi.mulSingle_eq_of_ne hj _)⟩
  · intro a ha
    let t (i : Fin k) (j : Fin (l i + 1)) := a ((B).index i j)
    have ht (i : Fin k) : diagonalUnits (t i) ∈ integralSubgroup (valuation F).integer (l i) := by
      rw [integralSubgroup_eq_entrywise,diagonalUnits_mem_integralSubgroup_iff] at ha ⊢
      exact fun j => ha ((B).index i j)
    let x (i : Fin k) := (N i).κ ⟨_,ht i⟩
    have hx (i : Fin k) : x i ∈ (d i).lift.range := by rw [← (hN i).level]; exact ⟨_,rfl⟩
    obtain ⟨p,hp,hw,hg,hb⟩ := hφ.lift_compact_tuple hκ hskew h1 hD hd x hx
    refine ⟨p,?_,hw,fun i => ⟨t i,ht i,hb i⟩⟩
    apply kp_projection_injOn_lift_range D hp (by rw [← hM.level]; exact ⟨_,rfl⟩)
    have hπ : πb x = fun i => diagonalUnits (t i) := by
      funext i
      change projection (C i) ((N i).κ ⟨_,ht i⟩) = _
      rw [← (hN i).proj,(N i).proj_κ]
    rw [hg,hπ,← hM.proj,M.proj_κ]
    exact leviEmbedding_restrict_diagonal B a

end Langlands.KazhdanPatterson
