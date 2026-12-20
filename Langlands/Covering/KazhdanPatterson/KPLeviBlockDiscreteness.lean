import Langlands.Covering.KazhdanPatterson.KPLeviScalarLevels
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Discreteness from power subgroup coefficients on a covered block -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global GeneralLinear KTheory Langlands.Analysis
open Covering.GenuineAutomorphic Global.LeftCosetSpace
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction

namespace BlockQuotientMeasure
variable {H : Type} [Group H] {Δ : Subgroup H}
  [MeasurableSpace (LeftCosetSpace Δ)] (D : BlockQuotientMeasure Δ)

theorem fixed_of_central (g : H) (hg : g ∈ Δ) (hc : g ∈ Subgroup.center H)
    (v : Lp ℂ 2 D.ν) : blockQuotientL2Action D.ν D.hν g v = v := by
  have he (x : LeftCosetSpace Δ) : rightTranslate Δ g x = x := by
    obtain ⟨y,rfl⟩ := mk_surjective Δ x
    rw [rightTranslate_mk, Subgroup.mem_center_iff.mp hc y]
    exact mk_subgroup_mul Δ ⟨g,hg⟩ y
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (D.hν g)] with x hx
  exact hx.trans (congrArg v (he x))

theorem continuous_orbit [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [IsClosed (Δ : Set H)]
    [BorelSpace (LeftCosetSpace Δ)] (v : Lp ℂ 2 D.ν) :
    Continuous fun g => blockQuotientL2Action D.ν D.hν g v := by
  have := D.hfin
  let t : C(H × LeftCosetSpace Δ, LeftCosetSpace Δ) := ⟨fun p => rightTranslate Δ p.1 p.2, by
    have h := isOpenQuotientMap_mk Δ
    rw [← (IsOpenQuotientMap.id.prodMap h).continuous_comp_iff]
    exact h.continuous.comp (continuous_snd.mul continuous_fst)⟩
  exact (continuous_const (y := v)).compMeasurePreservingLp t.curry.continuous D.hν (by norm_num)

end BlockQuotientMeasure

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "G" => coveredBlock P B
local notation "N" => coveredBlockPowerSubgroup P B n
local notation "Γ" => C.coveredBlockAutomorphicSubgroup B
local notation "X" => fun i => C.inRank (B.size i)

/-- The embedding of the coefficient group in the specified covered block. -/
def blockCoeffHom (i : Fin B.length) : rootsOfUnity n K →* (G) i :=
  coveredBlockCoefficient P B (inl C.datum.cocycle) (kpNumberFieldAdelicProjection_inl C.datum) i

theorem blockCoeffHom_central (i : Fin B.length) (a : rootsOfUnity n K) :
    C.blockCoeffHom B i a ∈ Subgroup.center ((G) i) := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  exact Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp
    (C.datum.cocycle.inl_mem_center a) x.val.val))

theorem coveredBlockProjection_ker (i : Fin B.length) :
    (coveredBlockProjection P B i).ker = (C.blockCoeffHom B i).range := by
  ext x
  constructor
  · intro hx
    refine ⟨x.val.val.left,Subtype.ext (Subtype.ext ?_)⟩
    symm
    apply (kpNumberFieldAdelicProjection_eq_one_iff C.datum x.val.val).mp
    rw [← blockShapeSingleEmbedding_coveredBlockProjection x, MonoidHom.mem_ker.mp hx, map_one]
  · rintro ⟨a,rfl⟩
    exact coveredBlockProjection_coveredBlockCoefficient _ _ _ _ _ _

set_option maxHeartbeats 5500000 in
theorem continuous_blockQuotientL2Action (hr : 0 < r) (i : Fin B.length) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace (LeftCosetSpace ((Γ) i)) := borel _
    ∀ (D : BlockQuotientMeasure ((Γ) i)) (v : Lp ℂ 2 D.ν),
      Continuous fun g => blockQuotientL2Action D.ν D.hν g v := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let := ((X) i).topology
  let := ((X) i).group
  let := ((X) i).datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace ((Γ) i)) := borel _
  have : BorelSpace (LeftCosetSpace ((Γ) i)) := ⟨rfl⟩
  let e := (C.fullBlockHomeomorph B X hr i).toHomeomorph
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ht, hl, hsc, -⟩ := ((X) i).tensorTopology (B.positive i).ne'
  have : T2Space ((G) i) := e.symm.isEmbedding.t2Space
  have : SecondCountableTopology ((G) i) := e.symm.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace ((G) i) := e.symm.isClosedEmbedding.locallyCompactSpace
  have hσ := DFunLike.congr_fun ((X) i).projection_comp_rationalLift
  have hΔ := (kpTrace_automorphic_topology ((X) i).datum ((X) i).levels ((X) i).proj
    ((X) i).rationalLift hσ (B.positive i).ne' (fun a => Subtype.ext a.property)).1
  have : IsClosed ((Γ) i : Set ((G) i)) := by
    rw [← C.map_fullBlockEquiv_automorphicSubgroup B X hr i]
    exact e.isClosedMap _ hΔ
  exact fun D v => D.continuous_orbit v

/-- A genuine vector in the automorphic quotient of a covered block lies in
its discrete part if its cyclic coefficients on the power subgroup span a
finite-dimensional space. -/
theorem mem_block_discretePart (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c) (i : Fin B.length) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace (LeftCosetSpace ((Γ) i)) := borel _
    ∀ (D : BlockQuotientMeasure ((Γ) i)) (v : Lp ℂ 2 D.ν),
      (∀ a, blockQuotientL2Action D.ν D.hν (C.blockCoeffHom B i a) v = (C.ε.val a : ℂ) • v) →
      HasFiniteCyclicCoefficients ((blockQuotientL2Action D.ν D.hν).comp ((N) i).subtype) v →
      v ∈ discretePart (blockQuotientL2Action D.ν D.hν) := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace ((Γ) i)) := borel _
  intro D v hg hv
  have h := C.hasSmallScalarLevels B hr h1 i
  rw [C.coveredBlockProjection_ker] at h
  have : Finite (C.blockCoeffHom B i).range := (Set.finite_range (C.blockCoeffHom B i)).to_subtype
  refine h.mem_discretePart (ρ := blockQuotientL2Action D.ν D.hν) (v := v) ?_ (fun g x => Lp.norm_compMeasurePreserving x (D.hν g))
    (C.continuous_blockQuotientL2Action B hr i D v).continuousAt ?_ ?_ hv
  · rintro _ ⟨a,rfl⟩
    exact C.blockCoeffHom_central B i a
  · rintro _ ⟨a,rfl⟩ hn
    refine ⟨_,?_,hg a⟩
    intro ha
    have he : a = 1 := C.ε.property (Units.ext (by rw [map_one]; exact ha))
    exact hn (by rw [he,map_one])
  · rintro ⟨_,a,rfl⟩ hc
    exact D.fixed_of_central _ (Subgroup.mem_sup_right ⟨scalar a,rfl⟩) hc v

end KPTraceCoverData
end Langlands.KazhdanPatterson
