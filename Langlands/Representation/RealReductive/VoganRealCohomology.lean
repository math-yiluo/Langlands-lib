import Langlands.Representation.RealReductive.VoganExactCohomology
import Langlands.Representation.RealReductive.Vogan.RealParabolicInductionDerived
import Langlands.Representation.RealReductive.Vogan.CoinductionInStages

/-! # Real parabolic induction after derived induction -/

noncomputable section
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
open private compactlySplit restrictToCompact from
  Langlands.Representation.RealReductive.Vogan.RealParabolicCoinductionExact

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

set_option maxHeartbeats 1800000 in
/-- A map between real parabolic coinductions lifting a surjection is surjective. -/
theorem real_preserves_surjections :
    RelativePairHom.CoinductionPreservesSurjections.{v,u,v,u,max u w}
      P.realParabolicPairInclusion := by
  intro X Y U V c d hc hd f g hf hg he hs
  let E := restrictToCompact V
  obtain ⟨s,hsK,hfs⟩ := compactlySplit P (X := X) (Y := Y) f hs hf.1
  have hdK (k : P.zeroLevi.maximalCompact) (x : E.Space) :
      d (E.groupAction (P.zeroLeviCompactMap k) x) = Y.groupAction k (d x) := hd.2.1 k x
  have ht (k : P.zeroLevi.maximalCompact) (x : E.Space) :
      (s.comp d) (E.groupAction (P.zeroLeviCompactMap k) x) = X.groupAction k ((s.comp d) x) := by
    rw [LinearMap.comp_apply, hdK, hsK, LinearMap.comp_apply]
  obtain ⟨r,⟨hr,hcr⟩,_⟩ := P.realParabolicCoinductionCompact X U c E hc (s.comp d) ht
  obtain ⟨_,_,hu⟩ := P.realParabolicCoinductionCompact Y V d E hd d hdK
  have hgr : E.IntertwinesAlong V (MonoidHom.id _) R.kAlgebra.incl (g.comp r) := by
    constructor
    · intro k x
      exact (congrArg g (hr.1 k x)).trans (hg.1 k (r x))
    · intro z x
      exact (congrArg g (hr.2 z x)).trans (hg.2 z.val (r x))
  have heq : d.comp (g.comp r) = d := by
    rw [← LinearMap.comp_assoc, he, LinearMap.comp_assoc, hcr, ← LinearMap.comp_assoc, hfs,
      LinearMap.id_comp]
  have h : g.comp r = LinearMap.id := (hu _ ⟨hgr,heq⟩).trans
    (hu LinearMap.id ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl⟩).symm
  exact fun x => ⟨r x,LinearMap.congr_fun h x⟩

variable {K : Type v} [Group K] [TopologicalSpace K]
  {L : Type u} [LieRing L] [LieAlgebra ℂ L] {B : HarishChandraPair K L}

/-- Map for induction from a pair over the real parabolic to the ambient pair. -/
def realInductionMap (i : B.RelativePairHom P.realParabolicPair) :
    B.RelativePairHom R.harishChandraPair := P.realParabolicPairInclusion.comp i

variable {i : B.RelativePairHom P.realParabolicPair} {n : ℕ} {W : ModuleRep.{v,u,max u v w} B}

/-- For a second stage given by real parabolic coinduction, the first stage
may be taken in any derived degree. -/
theorem derived_realInductionMap {X : ModuleRep.{v,u,max u v w} P.realParabolicPair}
    {V : ModuleRep.{v,u,max u v w} R.harishChandraPair} {e : V.Space →ₗ[ℂ] X.Space}
    (h : IsDerivedRightAdjointValue i n W X)
    (he : ModuleRep.IsRightAdjointValue P.realParabolicPairInclusion X V e) :
    IsDerivedRightAdjointValue (P.realInductionMap i) n W V := by
  obtain ⟨I,J,hi,hj,hx⟩ := h
  have hp : P.realParabolicPairInclusion.IsGeometric :=
    P.realParabolicZuckermanMap_isGeometric.comp P.realParabolicCoinductionMap_isGeometric
  obtain ⟨D,hd⟩ := ModuleCochainComplex.exists_rightAdjointComplex.{v,u,v,u,w} hp J
  exact ⟨I,D,hi,hj.comp hd,hd.cohomology (real_preserves_surjections.{u,v,max v w} P) hx he⟩

/-- The Harish-Chandra module of normalized induction realizes the composite
when the normalized parabolic coefficient realizes the first derived value. -/
theorem derived_realParabolicInducedHC
    (σ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (ha : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    (h : IsDerivedRightAdjointValue i n W
      (P.realParabolicCoefficient (realParabolicInducingHC.{u,v,max u w} P σ) ν)) :
    IsDerivedRightAdjointValue (P.realInductionMap i) n W
      (realParabolicInducedHC.{u,v,max u w} P σ ν) := by
  obtain ⟨_,he⟩ := realParabolicInductionAdjoint.{u,v,max u w} P σ ν ha
  exact P.derived_realInductionMap h he

end Langlands.RealReductive.ParabolicPair
