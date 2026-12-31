import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.OriginalLeviCocharacter
import Langlands.GroupScheme.Rational.ParabolicRootRadicals
import Langlands.Representation.Plancherel.DynamicCommonLeviPresentationComparison
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.CompactOpenCoverUnimodularityProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Cocharacters, compact pictures and measures for rational Levi charts -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviPresentationComparison
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  (L Q : SourceLevi X M)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G

/-- A cocharacter realizing precisely the prescribed Levi, parabolic and radical. -/
theorem exists_presentation : ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G, Realizes χ χ L.L.incl L.L.levi L.L.radical := by
  obtain ⟨χ,hχ⟩ := (parabolicDynamic F X.G L.L.reductive L.L.P L.L.incl
    L.L.parabolic.isClosedSubgroup).mp L.L.parabolic
  obtain ⟨ψ,_,hp⟩ := L.L.rational.exists_centralCocharacter_of_dynamicParabolic
    L.L.reductive χ ⟨L.L.parabolic.isClosedSubgroup.mono_overHom,hχ⟩
  have hc := L.L.rational.centralizer_eq_of_dynamicParabolic L.L.reductive ψ hp
  have hM : IsClosedSubgroup (L.L.levi ≫ L.L.incl) :=
    L.L.rational.isClosedSubgroup.comp L.L.parabolic.isClosedSubgroup
  have := L.L.reductive.smooth
  refine ⟨ψ ≫ L.L.levi ≫ L.L.incl, hp.2, hc.symm, ?_⟩
  exact Dynamic.range_comp_radical_eq_unipotent_of_reductive_centralizer _ hp
    ⟨hM.mono_overHom,hc.symm⟩ M.D.reductive L.L.unipotent

variable {L Q} {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G}

theorem common_centralizer (h : CommonLevi L Q)
    (hχ : Realizes χ χ L.L.incl L.L.levi L.L.radical)
    (hψ : Realizes ψ ψ Q.L.incl Q.L.levi Q.L.radical) :
    Dynamic.centralizer ψ = Dynamic.centralizer χ := by
  rw [← hψ.levi, ← hχ.levi, h.1]

theorem common_inclusion (h : CommonLevi L Q) (x : M₀) :
    L.L.chart.i x = Q.L.chart.i x := by rw [L.L.points,Q.L.points,h.1]

theorem radical_eq (hψ : Realizes χ ψ L.L.incl L.L.levi L.L.radical) :
    L.L.chart.U = radical ψ := by
  rw [L.L.range, ← radicalPoints_eq χ ψ hψ]
  rfl

theorem levi_range (hψ : Realizes χ ψ L.L.incl L.L.levi L.L.radical) :
    (rationalPoints.map (L.L.levi ≫ L.L.incl)).range = levi χ :=
  leviPoints_eq χ ψ hψ

/-- Identify the original rational points with the literal ambient Levi. -/
def leviEquiv (hψ : Realizes χ ψ L.L.incl L.L.levi L.L.radical) : M₀ ≃ₜ* levi χ := by
  let f := rationalPoints.map (L.L.levi ≫ L.L.incl)
  have hi : IsClosedSubgroup (L.L.levi ≫ L.L.incl) :=
    L.L.rational.isClosedSubgroup.comp L.L.parabolic.isClosedSubgroup
  have : IsClosedImmersion (L.L.levi ≫ L.L.incl).hom.hom.left := hi
  have he : IsClosedEmbedding f := isClosedEmbedding_rationalPointMap F (L.L.levi ≫ L.L.incl).hom.hom
  let g := f.codRestrict (levi χ) (fun x => by rw [← levi_range hψ]; exact ⟨x,rfl⟩)
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => he.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y,hy⟩
    rw [← levi_range hψ] at hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨x,rfl⟩
  let e := MulEquiv.ofBijective g hg
  refine { e with
    continuous_toFun := he.continuous.subtype_mk _
    continuous_invFun := he.isInducing.continuous_iff.mpr ?_ }
  have h : f ∘ e.symm = Subtype.val := funext fun y => congrArg Subtype.val (e.apply_symm_apply y)
  change Continuous (f ∘ e.symm)
  rw [h]
  exact continuous_subtype_val

theorem leviEquiv_val (hψ : Realizes χ ψ L.L.incl L.L.levi L.L.radical) (x : M₀) :
    (leviEquiv hψ x).val = L.L.chart.i x := (L.L.points x).symm

theorem iwasawa (hψ : Realizes ψ ψ L.L.incl L.L.levi L.L.radical)
    {K : OpenSubgroup G₀} (hle : L.L.chart.K ≤ K.toSubgroup) (x : G₀) :
    ∃ p : parabolic ψ, ∃ k : K, x = p.val * k.val := by
  obtain ⟨m,u,k,hk,rfl⟩ := decompose L x
  have hm : L.L.chart.i m ∈ levi ψ := (leviEquiv_val hψ m) ▸ (leviEquiv hψ m).property
  have hu : u.val ∈ radical ψ := by rw [← radical_eq hψ]; exact u.property
  refine ⟨⟨_,(parabolic ψ).mul_mem ?_ ?_⟩, ⟨k,hle hk⟩,rfl⟩
  · exact SubgroupFunctor.le_def.mp (Dynamic.centralizer_le_parabolic ψ) _ hm
  · exact SubgroupFunctor.le_def.mp (Dynamic.unipotent_le_parabolic ψ) _ hu

variable (L Q)

theorem radical_cover : ∀ x : L.L.chart.U, ∃ K : OpenSubgroup L.L.chart.U,
    IsCompact (K : Set L.L.chart.U) ∧ x ∈ K := by
  obtain ⟨ψ,hψ⟩ := exists_presentation L
  rw [radical_eq hψ]
  intro x
  obtain ⟨K,hK,hx⟩ := BruhatTits.DynamicUnipotentContainment.exists_compactOpenSubgroup ψ
    {x} isCompact_singleton
  exact ⟨K,hK,hx rfl⟩

theorem radical_measure : Nonempty (RadicalMeasure L Q) := by
  let H := L.L.chart.U.subgroupOf Q.L.chart.U
  have hh : IsClosed (H : Set Q.L.chart.U) := L.L.chart.closed.preimage continuous_subtype_val
  let : LocallyCompactSpace Q.L.chart.U := Q.L.chart.closed.locallyCompactSpace
  let : SecondCountableTopology Q.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace H := hh.locallyCompactSpace
  have h := Haar.compactOpenCoverUnimodularity (radical_cover Q)
  have := h.1 Q.L.chart.du
  have := h.2 H hh Measure.haar
  obtain ⟨ν,hν⟩ := compatibleMeasureExists H hh Q.L.chart.du Measure.haar
  exact ⟨⟨hh,Measure.haar,ν,hν⟩⟩

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
