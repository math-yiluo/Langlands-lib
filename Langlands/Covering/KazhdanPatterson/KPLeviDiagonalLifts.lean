import Langlands.Covering.KazhdanPatterson.KPLeviNormalizedTensor
import Langlands.Covering.KazhdanPatterson.KPLeviUnitDetection
import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator

/-! # Diagonal and scalar lifts for common Levi power pairs -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel ClosedSemidirect
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r k n : ℕ}

/-- The standard shape associated to a family of positive block sizes in successor form. -/
abbrev kpLeviShape (m : Fin k → ℕ) (hs : ∑ i, (m i + 1) = r) : BlockShape r :=
  ⟨k,fun i => m i + 1,fun _ => Nat.succ_pos _,hs⟩

variable (B : BlockShape r)

theorem leviEmbedding_restrict_diagonal (t : Fin r → Fˣ) :
    B.leviEmbedding F (fun i => diagonalUnits (fun j => t (B.index i j))) = diagonalUnits t := by
  rw [leviEmbedding_diagonalUnits]
  congr 1
  funext a
  change t (B.indexEquiv (B.indexEquiv.symm a)) = t a
  rw [Equiv.apply_symm_apply]

theorem leviEmbedding_scalar_diagonal (a : Fin B.length → Fˣ) :
    B.leviEmbedding F (B.blockScalarLevi F a) = diagonalUnits (fun j => a (B.coordinateBlock j)) := by
  refine Eq.trans (congrArg (B.leviEmbedding F) ?_) (leviEmbedding_diagonalUnits B (fun i _ => a i))
  funext i
  apply Units.ext
  rfl

variable {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {J : Type} [Group J] {α : J →* leviPreimage B σ}

/-- Every valuation diagonal whose block sums are multiples of the cover degree
lifts to the power image, with no specification of its central coordinate. -/
theorem IsKPLeviPowerMap.exists_torus
    (ha : IsKPLeviPowerMap B n (coveredLeviBlockProjection B σ) α)
    (ϖ : Fˣ) (t : Fin r → ℤ) (ht : ∀ i, (n : ℤ) ∣ ∑ j, t (B.index i j)) :
    ∃ h, projection σ (α h).val = torus ϖ t := by
  let b : B.Levi F := fun i => diagonalUnits (fun j => ϖ ^ t (B.index i j))
  obtain ⟨x,hx⟩ := ha.1 b
  have hm : x ∈ α.range := by
    rw [ha.2.1,Subgroup.mem_comap,hx,mem_blockPowerQuotientMap_ker_iff]
    intro i
    obtain ⟨z,hz⟩ := ht i
    rw [mem_determinantPowerSubgroup]
    refine ⟨ϖ ^ z,?_⟩
    simp only [b,determinant_diagonalUnits,diagonalDeterminant_apply]
    rw [← zpow_natCast,← zpow_mul,mul_comm z,← hz]
    clear hz
    induction (Finset.univ : Finset (Fin (B.size i))) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.sum_insert hj,Finset.prod_insert hj,zpow_add,ih]
  obtain ⟨h,rfl⟩ := hm
  refine ⟨h,?_⟩
  rw [← leviEmbedding_coveredLeviBlockProjection B σ (α h),hx]
  exact leviEmbedding_restrict_diagonal B (fun i => ϖ ^ t i)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {hn : (n : F) ≠ 0} {D : LocalSplitData (projection σ)}

/-- Integral block scalars lift to the scalar subgroup of the Levi level. -/
theorem exists_kpLevelScalar (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (a : Fin B.length → Fˣ) (ha : ∀ i, a i ∈ FML.unitGroup F) :
    ∃ u : kpLevelScalars (coveredLeviBlockProjection B σ)
        (D.lift.range.comap (leviPreimage B σ).subtype),
      projection σ u.val.val = diagonalUnits (fun j => a (B.coordinateBlock j)) := by
  have hk : B.leviEmbedding F (B.blockScalarLevi F a) ∈ D.base := by
    change _ ∈ D.base.toSubgroup
    rw [hD.1,leviEmbedding_scalar_diagonal,diagonalUnits_mem_integralSubgroup_iff]
    exact fun _ => ha _
  let x : leviPreimage B σ := ⟨D.lift ⟨_,hk⟩,B.blockScalarLevi F a,(D.projects ⟨_,hk⟩).symm⟩
  have hx : coveredLeviBlockProjection B σ x = B.blockScalarLevi F a := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection]
    exact D.projects ⟨_,hk⟩
  refine ⟨⟨x,⟨⟨_,rfl⟩,?_⟩⟩,?_⟩
  · change coveredLeviBlockProjection B σ x ∈ Subgroup.center _
    rw [hx]
    exact B.blockScalarLevi_mem_center F a
  · exact (D.projects ⟨_,hk⟩).trans (leviEmbedding_scalar_diagonal B a)

section Successor
variable {m : Fin k → ℕ} {hs : ∑ i, (m i + 1) = r+1}
  {σ' : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D' : LocalSplitData (projection σ')} {G Z : Fin k → Type} [∀ i, Group (G i)] [∀ i, Group (Z i)]
  {A : Type} [Group A]
local notation "L" => kpLeviShape m hs
local notation "Θ" => kpParabolicTriple σ' D' hn L

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpLeviUnitDiagonal_eq (i : Fin k) (a : Fˣ) :
    kpLeviUnitDiagonal (L).indexEquiv i a = fun j => if (L).coordinateBlock j = i then a else 1 := by
  funext j
  obtain ⟨⟨l,b⟩,rfl⟩ := (L).indexEquiv.surjective j
  rw [kpLeviUnitDiagonal_apply,BlockShape.coordinateBlock,Equiv.symm_apply_apply]

/-- The two kinds of lifts for unit detection follow from the power image and
inclusion of the compact block scalars in the ambient scalar subgroup. -/
theorem KPLeviDiagram.hasBlockLifts (hD : IsKPNormalizedIntegralSplitData σ' D' hn)
    (Δ : letI := D'.topology; KPLeviDiagram Θ J G)
    (M : CoverSphericalModel (valuation F) r σ'.Extension A)
    (N : ∀ i, CoverSphericalModel (valuation F) (m i) (G i) (Z i))
    (hproj : M.proj = projection σ') (hrange : M.κ.range = D'.lift.range) (hn' : M.n = n) :
    letI : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI := D'.topology
    letI : LocallyCompactSpace σ'.Extension := D'.locallyCompactSpace
    letI : NonarchimedeanGroup σ'.Extension := D'.nonarchimedeanGroup
    IsKPLeviPowerMap L n (coveredLeviBlockProjection L σ') Δ.α →
    kpLevelScalars (coveredLeviBlockProjection L σ')
      (D'.lift.range.comap (leviPreimage L σ').subtype) ≤ Δ.U →
    Δ.presentation.HasBlockLifts (L).indexEquiv N M := by
  let : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  let := D'.topology
  let : LocallyCompactSpace σ'.Extension := D'.locallyCompactSpace
  let : NonarchimedeanGroup σ'.Extension := D'.nonarchimedeanGroup
  intro ha hu
  constructor
  · intro t ht
    rw [hn'] at ht
    obtain ⟨h,hh⟩ := ha.exists_torus _ M.ϖ t ht
    obtain ⟨p,hp,_⟩ := Δ.power h
    exact ⟨p,by rw [hp,hproj]; exact hh⟩
  · intro i a hai
    obtain ⟨u,hu'⟩ := exists_kpLevelScalar L hD (fun l => if l = i then a else 1)
      (fun l => by split <;> first | exact hai | exact one_mem _)
    let y : (Θ).M := u.val
    obtain ⟨p,hp,hw,hb⟩ := Δ.lift ((Θ).sectionM y) 1 ⟨u.val,hu u.property⟩ 1
      (by rw [(Θ).projection_sectionM,map_one,one_mul])
    have hk : u.val.val ∈ D'.lift.range := u.property.1
    rw [(Θ).projection_sectionM] at hw
    refine ⟨p,?_,?_,?_,?_⟩
    · rw [hp,hrange]; exact hk
    · rw [hp,hproj,kpLeviUnitDiagonal_eq]; exact hu'
    · exact hw.trans (halfModulus_eq_one_of_mem_compactOpen (T := Θ) (m := y)
        (kpLiftOpenSubgroup σ' D') hD.compact_open.1 hk)
    · intro l
      rw [hb,map_one,Subgroup.coe_one,one_mul,Pi.one_apply,map_one]
      exact ⟨one_mem _,1,(map_one _).symm⟩

end Successor
end Langlands.KazhdanPatterson
