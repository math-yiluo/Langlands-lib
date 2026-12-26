import Langlands.Endoscopy.Weighted.CommonAdjointModels
import Langlands.Endoscopy.Weighted.CommonPosition
import Langlands.Endoscopy.Weighted.CommonCoverFamily
import Langlands.GroupScheme.Derived.SplitTorusCommutators
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Integral tori in the common covering Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme

section Tori
variable {k K : Type} [Field k] [Field K] [Algebra k K]

set_option maxHeartbeats 1200000 in
/-- The cocharacter condition on the split torus suffices for a morphism
of the original tori, including when the Levi map has a kernel. -/
theorem IsLeviTorusMap.factors {P N : DiagramPinned k K} {f : P.group ⟶ N.group}
    {e : P.datum.Y →ₗ[ℤ] N.datum.Y} (h : IsLeviTorusMap (p := P) (n := N) f e) :
    ∃ t : P.pin.torus.toGrp ⟶ N.pin.torus.toGrp,
      t ≫ N.pin.inclusion = P.pin.inclusion ≫ f := by
  let b := algebraBaseMap k K
  have : Flat b := (fieldExtension_fpqc k K).2.1
  have : Surjective b := (fieldExtension_fpqc k K).1
  have : QuasiCompact b := (fieldExtension_fpqc k K).2.2
  have : Mono N.pin.inclusion.hom.hom := N.closed_torus.mono_overHom
  have hr : (SubgroupFunctor.range N.pin.inclusion).IsRepresentedBy N.pin.inclusion :=
    ⟨inferInstance, rfl⟩
  apply hr.exists_comp_eq
  apply SubgroupFunctor.le_range_of_baseChange_le b N.pin.inclusion
  rw [SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, Functor.map_comp]
  apply P.pin.isSplitTorus.range_le_of_cocharacters
  apply top_unique
  intro y _ U z
  refine (congrArg (fun a : (Gm (Spec (CommRingCat.of K))).toGrp ⟶
      (GroupScheme.baseChange b).obj N.group => z ≫ a.hom.hom ∈
    (SubgroupFunctor.range N.pin.toSplitPinning.inclusion).carrier U) (h y)).mpr ?_
  exact SubgroupFunctor.range_comp_le (CommGroupScheme.groupHom (e y))
    N.pin.toSplitPinning.inclusion U (SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩)

/-- Reflect commutation through the derived inclusion and central isogeny,
then use self-centralization of the maximal torus in the pinned Levi. -/
private theorem pinned_factor {G H D : GroupScheme (Spec (CommRingCat.of k))}
    {d : D ⟶ G} {π : H ⟶ D} (c : IsSimplyConnectedDerivedCover d π)
    {M : DiagramPinned k K} (i : M.group ⟶ H) [Mono i.hom.hom]
    {T S : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ G)
    (j : S.toGrp ⟶ M.group) (a : S.toGrp ⟶ T.toGrp) (b : M.pin.torus.toGrp ⟶ T.toGrp)
    (ha : j ≫ i ≫ π ≫ d = a ≫ t) (hb : M.pin.inclusion ≫ i ≫ π ≫ d = b ≫ t) :
    ∃ r : S.toGrp ⟶ M.pin.torus.toGrp, r ≫ M.pin.inclusion = j := by
  have : Mono d.hom.hom := c.isDerivedSubgroup.1.mono_overHom
  have hr : (SubgroupFunctor.range M.pin.inclusion).IsRepresentedBy M.pin.inclusion :=
    ⟨M.closed_torus.mono_overHom, rfl⟩
  apply hr.exists_comp_eq
  have hm := IsConnectedReductive.of_fieldExtension (K := K) M.pin.isConnectedReductive
  rw [← maximalTorusCentralizer k M.group hm _ _ M.maximal_ground,
    ← torusCentralizer_comp_comap_of_mono _ i,
    ← c.isSimplyConnectedCover.isCentralIsogeny.torusCentralizer_comap M.maximal_ground.1,
    ← torusCentralizer_comp_comap_of_mono _ d,
    ← SubgroupFunctor.range_comp_le_iff, ← SubgroupFunctor.range_comp_le_iff,
    ← SubgroupFunctor.range_comp_le_iff]
  simp only [Category.assoc, ha, hb]
  exact (SubgroupFunctor.range_comp_le a t).trans (range_le_torusCentralizer_of_factor _ t b rfl)

end Tori

namespace Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1600000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}
namespace Attached
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i) (J : D₀.Refined)
namespace CoverMap
variable {N} (U₁ : N.CoverMap)
open Langlands.Geometry.Building

variable (T : IntegralPosition A)

include T in
/-- Use the positioned torus even if the centralizer model also carries
a different maximal torus. -/
theorem exists_pinnedPosition : ∃ D₂ : U₁.cv.TorusModel, U₁.PinnedPosition D₂ := by
  let J₁ := D₀.model (D₀.z i)
  let t := T.t ≫ n.pin.inclusion ≫ A.right.hom ≫ J₁.q.hom
  have ht : IsMaximallySplitMaximalTorus t := by
    simpa only [Category.assoc] using T.maximal.comp_iso J₁.q
  obtain ⟨z⟩ := T.extends_twist J₁
  obtain ⟨c₁, _⟩ := N.models.levi.2.1
  obtain ⟨_, _, ha, hcent⟩ := N.models.centralizer
  have hD : IsConnectedReductive N.point.D := IsConnectedReductive.of_iso
    N.models.model.model.genericIso.symm (N.models.model.reductive.isConnectedReductive_algebraMap F)
  have hJ : IsConnectedReductive J₁.H := IsConnectedReductive.of_iso J₁.q.symm Q.point.red
  have hd := isMaximallySplitMaximalTorus_comp_centralizer ha hcent hD hJ ht
  obtain ⟨S₁, hS, ⟨φ⟩, hlev, Ts, ts, g₁, hts, hg, T₁, hT, hT'⟩ :=
    simplyConnectedCoverModel N.models.model.model N.models.model.reductive _ hd.1 T.model
      T.reductive ⟨z.comp c₁⟩ U₁.cv.d U₁.cv.πD U₁.cv.isCover
  have htg : ts ≫ U₁.cv.πD ≫ U₁.cv.d = (g₁ ≫ T.t) ≫ n.pin.inclusion ≫ N.large := by
    simpa only [large, J₁, t, Category.assoc] using hg
  have hle : SubgroupFunctor.range ts ≤
      (SubgroupFunctor.range N.small).comap (U₁.cv.πD ≫ U₁.cv.d) := by
    obtain ⟨l, hl⟩ := D₀.shift.face.centralizer.exists_comp_eq _
      (range_le_centralizer_groupHom_comp n.pin.inclusion D₀.shift.face.cochar)
    rw [← SubgroupFunctor.range_comp_le_iff, htg, ← hl, small, Category.assoc l]
    exact (SubgroupFunctor.range_comp_le _ _).trans (SubgroupFunctor.range_comp_le _ _)
  rw [← U₁.face.comp] at hle
  obtain ⟨tR, htR⟩ := U₁.cv.representsR.exists_comp_eq ts hle
  rw [← htR] at hts hT' htg
  let D₂ : U₁.cv.TorusModel := ⟨S₁, hS, φ, hlev.symm.trans U₁.cv.level, Ts, tR, hts, T₁, hT,
    Classical.choice hT'⟩
  refine ⟨D₂, ?_⟩
  obtain ⟨b, hb⟩ := D₀.shift.small.torus.factors
  let b' := b ≫ CommGroupScheme.groupHom D₀.shift.face.torusHom
  have hb' : D₀.upper.pin.inclusion ≫ (U₁.e.hom ≫ U₁.cv.iR) ≫ U₁.cv.πD ≫ U₁.cv.d =
      b' ≫ n.pin.inclusion ≫ N.large := by
    rw [Category.assoc U₁.e.hom, U₁.comp, small, ← Category.assoc D₀.upper.pin.inclusion, ← hb,
      Category.assoc, ← Category.assoc D₀.lower.pin.inclusion, ← D₀.shift.face.torusHom_comp]
    simp only [b', Category.assoc]
  have h₁ : (tR ≫ U₁.e.inv) ≫ (U₁.e.hom ≫ U₁.cv.iR) ≫ U₁.cv.πD ≫ U₁.cv.d =
      (g₁ ≫ T.t) ≫ n.pin.inclusion ≫ N.large := by
    rw [Category.assoc tR, Category.assoc U₁.e.hom, Iso.inv_hom_id_assoc, ← Category.assoc, htg]
  have : Mono (U₁.e.hom ≫ U₁.cv.iR).hom.hom := by
    have : Mono U₁.cv.iR.hom.hom := U₁.cv.representsR.1
    have : IsIso U₁.e.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso U₁.e).hom)
    rw [Grp.comp_hom_hom]
    infer_instance
  obtain ⟨r, hr⟩ := pinned_factor U₁.cv.isCover _ _ _ _ _ h₁ hb'
  exact ⟨r, by change tR = _; rw [← Category.assoc, hr, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

end CoverMap
end Attached

namespace Covers
open LocalGalois.Separable
variable {D₀} (C₂ : D₀.Covers M₀ E)

/-- Integral models and one unramified field containing the stages of the
pinned adjoint tori for every twist. -/
structure PinnedFamily where
  torus : ∀ i, (C₂.cover i).cv.TorusModel
  models : ∀ i, (C₂.cover i).PinnedModels (torus i)
  field : FiniteGaloisIntermediateField F Ω
  unramified : field.toIntermediateField ≤ inertiaFixedField F
  contains : ∀ i, (models i).stage.field ≤ field

theorem exists_pinnedFamily (ext : PinnedLeviExtensionStatement) (T : IntegralPosition A) :
    Nonempty C₂.PinnedFamily := by
  choose D₂ hD using fun i => (C₂.cover i).exists_pinnedPosition T
  let m₂ := fun i => Classical.choice ((C₂.cover i).exists_pinnedModels ext (hD i))
  let l := fun i => (m₂ i).stage.field
  have h : ∀ s : Finset D₀.Twists, (s.sup l).toIntermediateField ≤ inertiaFixedField F := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact bot_le
    | @insert i s hi ih =>
      rw [Finset.sup_insert]
      exact sup_le (m₂ i).stage.unramified ih
  exact ⟨D₂, m₂, Finset.univ.sup l, h _, fun i => Finset.le_sup (f := l) (Finset.mem_univ i)⟩

end Covers
end CommonTwists
end Unramified
end Langlands.Endoscopy.Weighted
