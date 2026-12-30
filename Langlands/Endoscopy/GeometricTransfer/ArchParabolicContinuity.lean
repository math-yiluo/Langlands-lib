import Langlands.Endoscopy.GeometricTransfer.ArchTestIntegral
import Langlands.Endoscopy.GeometricTransfer.KLeviTerms
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

/-! # Continuous parabolic integration in smooth archimedean charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
section Support
variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [Group M] [TopologicalSpace M]
  {B : TwistedSpace G G} {D : TwistedSpace M M} (P : Transfer.Archimedean.ParabolicChart B D)

omit [T2Space G] in
/-- Compact support may be checked after projection. Undo compact conjugation downstairs,
then use the closed product embedding there to bound the radical variable. -/
theorem integrable_parabolic {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (π : G → X) (τ : M → Y) (b : Y × P.U → X) (hb : Topology.IsClosedEmbedding b)
    (undo : P.K × X → X) (hu : Continuous undo)
    (he : ∀ (y : M) (u : P.U) (k : P.K),
      undo (k, π (B.conj k.val (B.right (P.j y) u.val))) = b (τ y, u))
    (w : P.K → ℂ) (hw : Continuous w) (f : G → ℂ) (hf : Continuous f)
    (hs : ∃ S : Set X, IsCompact S ∧ ∀ g, f g ≠ 0 → π g ∈ S) (y : M) :
    Integrable (fun z : P.U × P.K => w z.2 * f (B.conj z.2.val (B.right (P.j y) z.1.val)))
      (P.du.prod P.dk) := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  obtain ⟨S, hS, hs⟩ := hs
  have hQ := hb.isProperMap.isCompact_preimage
    (((isCompact_univ (X := P.K)).prod hS).image hu)
  refine Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.intro ((hQ.image continuous_snd).prod isCompact_univ) ?_)
  · exact (hw.comp continuous_snd).mul
      (hf.comp ((SimultaneousTransfer.ParabolicChart.continuous_conj B P.ambient).comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (P.ambient.continuous_right.comp (continuous_const.prodMk
            (continuous_subtype_val.comp continuous_fst))))))
  · intro z hz
    by_contra h
    exact hz ⟨⟨(τ y, z.1), ⟨(z.2, _), ⟨Set.mem_univ _, hs _ (right_ne_zero_of_mul h)⟩,
      he y z.1 z.2⟩, rfl⟩, Set.mem_univ _⟩

/-- Absolute convergence for ordinary compact support. -/
theorem integrable_sourceTerm (χ : G →* ℂˣ) (hc : Continuous fun g => (χ g : ℂ))
    (f : G → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) (y : M) :
    Integrable (fun z : P.U × P.K => (χ z.2.val : ℂ) *
      f (B.conj z.2.val (B.right (P.j y) z.1.val))) (P.du.prod P.dk) := by
  refine integrable_parabolic P id id _ P.product (fun z => B.conj z.1.val⁻¹ z.2) ?_
    (fun _ _ k => SimultaneousTransfer.ParabolicChart.conj_inv_conj B k.val _)
    (fun k => (χ k.val : ℂ)) (hc.comp continuous_subtype_val) f hf
    ⟨tsupport f, hs, fun _ h => subset_tsupport _ h⟩ y
  exact (SimultaneousTransfer.ParabolicChart.continuous_conj B P.ambient).comp
    ((continuous_subtype_val.comp continuous_fst).inv.prodMk continuous_snd)

end Support

namespace ArchLevi
variable {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {α : G ≅ G} {β : M ≅ M} (A : ArchLevi α β)
  (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints M)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints M)]

/-- Smoothness of the modulus factor and of the joint ambient argument. -/
def Smooth : Prop :=
  ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun y => (A.P.root y : ℂ)) ∧
  ContMDiff (𝓘(ℝ, W).prod (𝓘(ℝ, V).prod 𝓘(ℝ, V))) 𝓘(ℝ, V) ∞
    (fun z : rationalPoints M × rationalPoints G × rationalPoints G =>
      (rationalTwist α).conj z.2.2 ((rationalTwist α).right (A.P.j z.1) z.2.1))

local notation "src" => ArchTest.source 𝓘(ℝ, V) (rationalPoints G)
local notation "dst" => ArchTest.source 𝓘(ℝ, W) (rationalPoints M)

/-- Construct the continuous map from the smooth test statement and the chart. -/
def sourceTerm (test : Transfer.Archimedean.ParabolicTestStatement.{u}) (h : A.Smooth V W)
    (D : SourceData α) :
    letI := (src).topology
    letI := (dst).topology
    (src).tests →L[ℂ] (dst).tests := by
  let _ := rationalPoint_locallyCompactSpace F G
  let _ := rationalPoint_t2Space F G
  let _ := rationalPoint_locallyCompactSpace F M
  let _ := rationalPoint_t2Space F M
  have ht := test _ _ A.P V W V h.1 h.2 D.ω D.continuous
  refine (src).integralOperator (dst) (ArchTest.source_complete V (rationalPoints G))
    (ArchTest.source_complete W (rationalPoints M)) (CompactExhaustion.choice _)
    (A.P.du.prod A.P.dk) (fun y => (A.P.root y : ℂ)) (fun _ z => (D.ω z.2.val : ℂ))
    (fun y z => (rationalTwist α).conj z.2.val ((rationalTwist α).right (A.P.j y) z.1.val))
    (fun y f => integrable_sourceTerm A.P D.ω D.continuous f.val f.property.1.continuous
      f.property.2 y) ?_
  intro f
  change A.P.constant D.ω f.val ∈ (dst).tests
  rw [← ht.choose_spec f]
  exact (ht.choose f).property

theorem sourceTerm_apply (test : Transfer.Archimedean.ParabolicTestStatement.{u}) (h : A.Smooth V W)
    (D : SourceData α) (f : (src).tests) :
    (A.sourceTerm V W test h D f).val = A.P.constant D.ω f.val := rfl

end ArchLevi

namespace KOrbital.Component
variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} {β : M ≅ M}
  (c : Component α) (d : Component β)

/-- Supply only the chart, its smoothness, the character and Iwasawa conditions, and
finite dimensional models. The test integral and its continuity are constructed. -/
def termOfSmooth (test : Transfer.Archimedean.ParabolicTestStatement.{0}) :
    letI := c.affine
    letI := c.finiteType
    letI := c.norm
    letI := c.normedSpace
    letI := c.charts
    letI := d.affine
    letI := d.finiteType
    letI := d.norm
    letI := d.normedSpace
    letI := d.charts
    ∀ [FiniteDimensional ℝ c.V] [FiniteDimensional ℝ d.V] (A : ArchLevi α β),
      A.Smooth c.V d.V → A.Compatible c.D d.D → Term c d := by
  letI := c.affine
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  letI := d.affine
  letI := d.finiteType
  letI := d.norm
  letI := d.normedSpace
  letI := d.charts
  letI := c.lie
  letI := d.lie
  intro _ _ A h hc
  exact ⟨A, hc, A.sourceTerm c.V d.V test h c.D, fun _ => rfl⟩

end KOrbital.Component
end Langlands.Endoscopy.GeometricTransfer
