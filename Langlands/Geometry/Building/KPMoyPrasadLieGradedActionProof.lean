import Langlands.Geometry.Building.KPMoyPrasadLieGradedStatements
import Langlands.Geometry.Building.KPMoyPrasadModelComparison
import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint
import Langlands.Geometry.Building.KPMoyPrasadLieSpanProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieCommutatorGain
import Langlands.Geometry.Building.KPLieFiltrationDepthGain
import Langlands.Geometry.Building.KPMoyPrasadModelProof
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.Geometry.Building.KPMoyPrasadLiePeriodicProof

/-! # KP 13.3.4: the action of `P_{x,0}` on the Moy–Prasad Lie and dual graded pieces

This module proves `MoyPrasadLieGradedActionStatement` (Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), §13.3.4 and Proposition 13.2.5(2)) for the constructed lattices
`𝔤_{x,r} = Lie(𝒢_{x,r})`.

* Conjugation by `g ∈ P_{x,0}` extends to each model `𝒢_{x,r}` (`moyPrasadModelConjugation`),
  so `P_{x,0}` stabilizes every `𝔤_{x,r}`.
* The commutator bound `[P_{x,r}, P_{x,s}] ⊆ P_{x,r+s}` descends from the maximal unramified
  extension (`minimalCongruentMoyPrasad_commutator_mem`); it gives the normality of `P_{x,0+}`.
* For `n ∈ P_{x,s}` with `s ≤ 1`, the congruence–Lie comparison of
  `map_sub_mem_lieLattice_of_congruence` gives `Ad(n) X - X ∈ 𝔤_{x,t+s}` for `X ∈ 𝔤_{x,t}`
  (`adjoint_sub_mem_moyPrasadLie`). The generic results of `KPLieFiltrationDepthGain` turn this
  gain into trivial actions of `P_{x,0+}` on the Lie and dual graded pieces.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel Pointwise commutatorElement
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment)

local instance : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

local notation "model" => P.moyPrasadModel hG hP h x
local notation "points" => P.minimalCongruentMoyPrasad h x
local notation "extend" => rationalExtend F (inertiaFixedField F) G

private abbrev upperPoints (r : ℝ≥0) :
    Subgroup (rationalPoints (baseChanged F (inertiaFixedField F) G)) :=
  let L := P.unramifiedApartmentLift.2
  L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r

/-- Level one congruence in the model at depth `r` is the point group at `r + 1`. -/
theorem moyPrasadModel_congruenceSubgroupAt_one (r : ℝ≥0) :
    (model r).congruenceSubgroupAt 1 = points (r + 1) := by
  let L := P.unramifiedApartmentLift.2
  have h1 : (((1 : ℕ+) : ℕ) : ℝ≥0) = 1 := Nat.cast_one
  have hpts := congruenceSubgroupAt_eq_integralPoints_of_lift
    (M := model r) (N := model (r + 1)) L (L.e x) r
    (P.moyPrasadModel_isSmooth hG hP h x r)
    (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x r) 1 (by
      rw [h1]
      exact P.moyPrasadModel_unramifiedIntegralPoints hG hP h x (r + 1))
  exact hpts.trans (P.moyPrasadModel_integralPoints hG hP h x (r + 1))

include hG hP in
/-- The model point comparisons identify a downstairs subgroup with the preimage upstairs. -/
theorem minimalCongruentMoyPrasad_eq_comap_model (r : ℝ≥0) :
    points r = (upperPoints P x r).comap extend := by
  unfold upperPoints
  rw [← P.moyPrasadModel_unramifiedIntegralPoints hG hP h x,
    ← (model r).integralPoints_eq_comap_baseChangeUnramified, P.moyPrasadModel_integralPoints]

/-- Extending conjugation by a depth-zero point uses normalization over the maximal
unramified integers. -/
def moyPrasadModelConjugation (r : ℝ≥0) {g : rationalPoints G} (hg : g ∈ points 0) :
    (model r).Hom (model r) (G.innerIso g).hom := by
  apply Classical.choice
  refine IntegralModel.unramifiedSmoothHomExtension F G G (G.innerIso g).hom _ _
    (P.moyPrasadModel_isSmooth hG hP h x r) (fun y hy => ?_)
  have hg' : extend g ∈ upperPoints P x 0 := by
    rw [P.minimalCongruentMoyPrasad_eq_comap_model hG hP h x 0] at hg
    exact hg
  rw [P.moyPrasadModel_unramifiedIntegralPoints] at hy ⊢
  rw [baseChange_innerIso_hom, ← rationalExtend_eq_baseChangeBasePoint,
    rationalPoints_map_innerIso]
  change extend g * y * (extend g)⁻¹ ∈ upperPoints P x r
  let L := P.unramifiedApartmentLift.2
  exact (Subgroup.mem_normalizer_iff.mp
    (L.buildingData.minimalCongruentMoyPrasad_normality L.centralizer_isTorus
      (L.e x) r hg') y).mp hy

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The rational adjoint action is the differential of inner conjugation. -/
theorem _root_.Langlands.GroupScheme.GenericLie.map_innerIso (g : rationalPoints G)
    (X : GenericLie 𝒪[F] G) :
    GenericLie.map 𝒪[F] (G.innerIso g).hom X = GenericLie.adjoint 𝒪[F] g X := by
  rw [GenericLie.map_apply, GenericLie.adjoint_apply, Lie.targetMapLinear_innerIso,
    constantPoint_eq_sectionsCoeffEquiv]

/-- Every depth-zero point preserves the lattice of the chosen model at each nonnegative depth. -/
theorem adjoint_mem_moyPrasadLie (r : ℝ≥0) {g : rationalPoints G} (hg : g ∈ points 0)
    {X : GenericLie 𝒪[F] G} (hX : X ∈ P.moyPrasadLie hG hP h x r) :
    GenericLie.adjoint 𝒪[F] g X ∈ P.moyPrasadLie hG hP h x r := by
  rw [← GenericLie.map_innerIso]
  exact (P.moyPrasadModelConjugation hG hP h x r hg).map_lieLattice_le
    (Submodule.mem_map_of_mem hX)

include hG hP in
/-- The commutator depth bound over the maximal unramified field descends to the
minimal congruent rational subgroups. -/
theorem minimalCongruentMoyPrasad_commutator_mem {a b : ℝ≥0} {g y : rationalPoints G}
    (hg : g ∈ points a) (hy : y ∈ points b) : ⁅g, y⁆ ∈ points (a + b) := by
  rw [P.minimalCongruentMoyPrasad_eq_comap_model hG hP h x _] at hg hy ⊢
  rw [Subgroup.mem_comap, map_commutatorElement]
  let L := P.unramifiedApartmentLift.2
  exact L.buildingData.minimalCongruentMoyPrasad_commutator_le L.centralizer_isTorus
    (L.e x) a b (Subgroup.commutator_mem_commutator hg hy)

/-- `P_{x,r+} = ⋃_{s > r} P_{x,s}`: the supremum is directed. -/
theorem mem_minimalCongruentMoyPrasadPlus {r : ℝ≥0} {n : rationalPoints G} :
    n ∈ P.minimalCongruentMoyPrasadPlus h x r ↔ ∃ s, r < s ∧ n ∈ points s := by
  have : Nonempty {s : ℝ≥0 // r < s} := ⟨⟨r + 1, lt_add_one r⟩⟩
  change n ∈ ⨆ (s : ℝ≥0) (_ : r < s), (P.minimalCongruentCentralizerFiltration h).moyPrasad x s ↔ _
  rw [iSup_subtype', Subgroup.mem_iSup_of_directed]
  · exact ⟨fun ⟨s, hs⟩ => ⟨s.1, s.2, hs⟩, fun ⟨s, hs, hn⟩ => ⟨⟨s, hs⟩, hn⟩⟩
  · intro s s'
    exact ⟨⟨min s.1 s'.1, lt_min s.2 s'.2⟩,
      (P.minimalCongruentCentralizerFiltration h).moyPrasad_antitone x (min_le_left _ _),
      (P.minimalCongruentCentralizerFiltration h).moyPrasad_antitone x (min_le_right _ _)⟩

include hG hP in
/-- **KP Proposition 13.2.5(2) at depth zero.** `P_{x,0+}` is normal in `P_{x,0}`: for
`g ∈ P_{x,0}` and `n ∈ P_{x,s}`, `g n g⁻¹ = [g, n] n ∈ P_{x,s}`. -/
theorem minimalCongruentMoyPrasadPlus_normal :
    ((P.minimalCongruentMoyPrasadPlus h x 0).subgroupOf (points 0)).Normal := by
  constructor
  intro n hn g
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  obtain ⟨s, hs, hns⟩ := (P.mem_minimalCongruentMoyPrasadPlus h x).1 hn
  refine (P.mem_minimalCongruentMoyPrasadPlus h x).2 ⟨s, hs, ?_⟩
  have hc := P.minimalCongruentMoyPrasad_commutator_mem hG hP h x g.property hns
  rw [zero_add] at hc
  have e : ((g * n * g⁻¹ : points 0) : rationalPoints G) =
      ⁅(g : rationalPoints G), (n : rationalPoints G)⁆ * n := by
    rw [commutatorElement_def]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [e]
  exact mul_mem hc hns

/-- **Depth gain on the model lattices.** If `𝔤_{x,t+1} = 𝔪 𝔤_{x,t}` for all `t`, `s ≤ 1` and
`n ∈ P_{x,s}`, then `Ad(n) X - X ∈ 𝔤_{x,t+s}` for `X ∈ 𝔤_{x,t}`. Conjugation by `n` extends to
`𝒢_{x,t}`, and for `g ∈ 𝒢_{x,t}(𝒪)_1 = P_{x,t+1}` the commutator `n g n⁻¹ g⁻¹` lies in
`P_{x,t+s+1} = 𝒢_{x,t+s}(𝒪)_1`. -/
theorem adjoint_sub_mem_moyPrasadLie
    (hper : ∀ t : ℝ≥0, P.moyPrasadLie hG hP h x (t + 1) = 𝓂[F] • P.moyPrasadLie hG hP h x t)
    {s : ℝ≥0} (hs : s ≤ 1) {n : rationalPoints G} (hn : n ∈ points s) (t : ℝ≥0)
    {X : GenericLie 𝒪[F] G} (hX : X ∈ P.moyPrasadLie hG hP h x t) :
    GenericLie.adjoint 𝒪[F] n X - X ∈ P.moyPrasadLie hG hP h x (t + s) := by
  let : HenselianLocalRing 𝒪[F] := Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
  have hn0 : n ∈ points 0 :=
    (P.minimalCongruentCentralizerFiltration h).moyPrasad_antitone x (zero_le : (0 : ℝ≥0) ≤ s) hn
  rw [← GenericLie.map_innerIso]
  refine IntegralModel.map_sub_mem_lieLattice_of_congruence
    (P.moyPrasadModel_isSmooth hG hP h x t) (P.moyPrasadModel_isSmooth hG hP h x (t + s))
    (P.moyPrasadModelConjugation hG hP h x t hn0)
    (P.moyPrasadModelHom hG hP h x (le_self_add : t ≤ t + s)) (fun g => ?_) ?_ hX
  · have hg : g.val ∈ points (t + 1) :=
      (P.moyPrasadModel_congruenceSubgroupAt_one hG hP h x t).le g.property
    have hc := P.minimalCongruentMoyPrasad_commutator_mem hG hP h x hn hg
    have e : s + (t + 1) = t + s + 1 := by ring
    rw [e, commutatorElement_def] at hc
    rw [P.moyPrasadModel_congruenceSubgroupAt_one hG hP h x, rationalPoints_map_innerIso]
    exact hc
  · have hle := P.moyPrasadLie_antitone hG hP h x (add_le_add (le_refl t) hs)
    rw [hper t] at hle
    exact hle

include hG in
/-- Every `n ∈ P_{x,0+}` has a positive depth gain at most one on the constructed filtration. -/
theorem exists_hasDepthGain (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hOrder : MinimalCongruentOrderStatement.{u})
    (hper : ∀ t : ℝ≥0, P.moyPrasadLie hG hP h x (t + 1) = 𝓂[F] • P.moyPrasadLie hG hP h x t)
    {n : rationalPoints G} (hn : n ∈ P.minimalCongruentMoyPrasadPlus h x 0) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ (P.lieFiltrationData hZ hU hOrder hP).HasDepthGain x n s := by
  obtain ⟨s, hs, hns⟩ := (P.mem_minimalCongruentMoyPrasadPlus h x).1 hn
  refine ⟨min s 1, lt_min hs one_pos, min_le_right _ _, fun t X hX => ?_⟩
  rw [← moyPrasadLieSpan F G P hG hZ hU hOrder hP h x] at hX ⊢
  exact P.adjoint_sub_mem_moyPrasadLie hG hP h x hper (min_le_right _ _)
    ((P.minimalCongruentCentralizerFiltration h).moyPrasad_antitone x (min_le_left _ _) hns) t hX

include hG in
/-- `P_{x,0}` stabilizes every constructed lattice `𝔤_{x,r}`, `r ≥ 0`. -/
theorem minimalCongruentMoyPrasad_le_filtrationStabilizer (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hOrder : MinimalCongruentOrderStatement.{u}) :
    points 0 ≤ (P.lieFiltrationData hZ hU hOrder hP).filtrationStabilizer x := by
  intro g hg t X hX
  rw [← moyPrasadLieSpan F G P hG hZ hU hOrder hP h x] at hX ⊢
  exact ⟨P.adjoint_mem_moyPrasadLie hG hP h x t hg hX,
    P.adjoint_mem_moyPrasadLie hG hP h x t (inv_mem hg) hX⟩

end Langlands.Geometry.Building.ParahoricBuildingData

namespace Langlands.Geometry.Building

/-- **KP 13.3.4 and Proposition 13.2.5(2), given the periodicity of KP 13.3.1.** -/
theorem moyPrasadLieGradedAction_of_periodic (hPer : MoyPrasadLiePeriodicStatement.{u}) :
    MoyPrasadLieGradedActionStatement.{u} := by
  intro F _ _ _ _ G _ P hZ hU hOrder hP h x
  have hPx := hPer F G P moyPrasadModel hZ hU hOrder hP h
  have hN := fun n (hn : n ∈ P.minimalCongruentMoyPrasadPlus h x 0) =>
    P.exists_hasDepthGain moyPrasadModel hP h x hZ hU hOrder (hPx.1 x) hn
  exact ⟨P.minimalCongruentMoyPrasad_le_filtrationStabilizer moyPrasadModel hP h x hZ hU hOrder,
    P.minimalCongruentMoyPrasadPlus_normal moyPrasadModel hP h x,
    fun r => ⟨ParahoricBuildingData.LieFiltrationData.actsTriviallyOnGraded_of_hasDepthGain
      hPx.2 hN r,
      ParahoricBuildingData.LieFiltrationData.actsTriviallyOnDualGraded_of_hasDepthGain
      hPx.2 hN r⟩⟩


/-- **KP 13.3.4 and Proposition 13.2.5(2) for the constructed lattices.** `P_{x,0}` stabilizes
the constructed Lie filtration, `P_{x,0+}` is normal in `P_{x,0}`, and `P_{x,0+}` acts trivially
on every graded piece `𝔤_{x,r}/𝔤_{x,r+}` and `𝔤*_{x,r}/𝔤*_{x,r+}`, `r ∈ ℝ`. -/
theorem moyPrasadLieGradedAction : MoyPrasadLieGradedActionStatement.{u} :=
  moyPrasadLieGradedAction_of_periodic moyPrasadLiePeriodic

end Langlands.Geometry.Building
