import Langlands.Ngo.Hitchin.KostantPointedDefect
import Langlands.Ngo.Hitchin.PointedStratumDefectProof
import Langlands.Ngo.Hitchin.ComponentFrameLevelProof
import Langlands.Ngo.Hitchin.PicardDiscProductProof
import Langlands.Ngo.Hitchin.FixedTorusTangentProof
import Langlands.Ngo.Hitchin.FixedTorusCoinvariantsProof
import Langlands.Ngo.Hitchin.CoinvariantFinitenessProof
import Langlands.Ngo.Hitchin.FiniteFrameCoverProof
import Langlands.Ngo.Hitchin.SectionSpaceProof
import Langlands.Ngo.CameralTwistedComparisonProof
import Langlands.Ngo.PinnedCentralizerProof
import Langlands.Ngo.CameralDilationProof
import Langlands.Ngo.CameralTwistedFixedProof
import Langlands.Ngo.CameralTwistedRootProof
import Langlands.Ngo.Hitchin.CameralLineChart
import Langlands.Ngo.Hitchin.TwistedTorusChartProof
import Langlands.Ngo.ToralTwistLinearizationProof
import Langlands.Ngo.CameralRegularEvaluationProof
import Langlands.Ngo.Hitchin.WeightedTwistProof

/-! # Comparison on the pointed chart of a pinned twist -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
universe u v w
namespace Langlands.Ngo.Hitchin
open ComponentFrame
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.Lie
open Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits (pullback)
open scoped Langlands.Ngo.Local
attribute [local instance] finite_weylGroup
set_option maxRecDepth 3000
set_option maxHeartbeats 5400000

private theorem kostantRegularMark
    {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
    {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
    {π : T ⟶ C} {F : DeckSections P H φ} {σ : SchemeAction H T} {hπ : σ.IsInvariant π}
    {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
    {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
    {L : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)}
    (A : SplitComponent X π F σ hπ a t r L) {rs : C.left.Opens}
    (ht : Set.range (t ≫ π.left) ⊆ (rs : Set C.left)) :
    ∃ y : Over.mk s ⟶ X, mark X y ≫ a.left = t ≫ π.left ∧
      mark X y (IsLocalRing.closedPoint k) ∈ regularOpen X rs a := by
  let m := (A.z ≫ A.ν) ≫ (splitCameralCover X P π a).hom
  have hm : m ≫ projection X (Over.mk s) = 𝟙 _ := by
    unfold m
    rw [Category.assoc]
    exact A.marked.1
  have hw : (m ≫ (family X (Over.mk s)).hom) ≫ X.hom = (Over.mk s).hom := by
    rw [Category.assoc]
    change m ≫ pullback.snd (Over.mk s).hom X.hom ≫ X.hom = _
    rw [← pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ (Over.mk s).hom) hm).trans (Category.id_comp _)
  let y : Over.mk s ⟶ X := Over.homMk (m ≫ (family X (Over.mk s)).hom) hw
  have hmy : mark X y = m := by
    apply pullback.hom_ext
    · exact (mark_projection X y).trans hm.symm
    · exact pullback.lift_snd _ _ _
  have he : mark X y ≫ a.left = t ≫ π.left := by
    rw [hmy, ← A.marked.2.1]
    change ((A.z ≫ A.ν) ≫ splitCameralFst X P π a ≫ (cameralCover X π a).hom) ≫ a.left = _
    simp only [Category.assoc, (cameral_isPullback X π a).w]
  refine ⟨y, he, ?_⟩
  rw [← he] at ht
  exact ht ⟨IsLocalRing.closedPoint k, rfl⟩

/-- The local product and both rank comparisons on the same Kostant chart. -/
theorem kostantPointedDefect : KostantPointedDefectStatement.{u,v,w} := by
  intro k₀ _ X₀ _ _ _ D M _ _ _ I _ N _ _ _ R _ G _ pin eR hgood Θ _ _ τ α ha
  obtain ⟨P₀, s, hfP, heP, hsP, hs⟩ := (EtaleRightTorsor.finiteFrameCover Θ).1 τ
  obtain ⟨U⟩ := ToralTwist.exists_of_descent X₀.hom τ α affineTwist twistMap
  obtain ⟨W⟩ := toralTwistWeyl X₀.hom τ α U
  let : IsAffineHom ((GroupScheme.baseChange X₀.hom).obj G).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom X₀.hom) (inferInstanceAs (IsAffineHom G.X.hom))
  obtain ⟨B, _⟩ := TwistedGroup.exists_of_descent affineTwist twistMap groupTwist τ
    (((GroupScheme.baseChange X₀.hom).mapAut G).comp (pinnedGroupAction pin eR ha))
  obtain ⟨V⟩ := (relativeVector G).1
  obtain ⟨V'⟩ := (relativeVector ((GroupScheme.baseChange X₀.hom).obj G)).1
  obtain ⟨V''⟩ := (relativeVector B.bundle).1
  obtain ⟨χ, ε, ⟨K⟩⟩ := ToralTwist.exists_pinnedPair pin eR ha U B V V' V''
    chevalleyRestriction kostantSection hgood
  obtain ⟨_, _, _, _, ⟨j, hj, _⟩, _⟩ := regularCentralizerComparison k₀ G pin hgood
    (adjointAction G) (vectorActions G).adjoint_spec χ K.isCharacteristic ε K.isKostant
  obtain ⟨C⟩ := K.exists_centralizer (β := pinnedDatumAction pin eR ha) j hgood hj
  refine ⟨P₀, hfP, heP, hsP, s, hs, U, W, B, V, V', V'', χ, ε, K, j, C, ?_⟩
  intro E C₀ rs₀ π₀ Z₀ σ₀ Jc σc hc J₀
  obtain ⟨L⟩ := toralTwistLinearization k₀ G pin hgood eR ha E
  have hsplit : HasSplitPresentation D C₀ :=
    L.hasSplitPresentation P₀.hom s weightedTwist D (scalarTwist _ D)
  have hg : GoodCharacteristic k₀ (pin.base.map eR) := by
    rwa [GoodCharacteristic, coxeterBound_map]
  obtain ⟨F⟩ := cameralTwistedFixed k₀ R _ hg X₀.hom τ α U
  obtain ⟨F'⟩ := cameralTwistedRoot k₀ R _ hg X₀.hom τ α U F
  obtain ⟨φ, hφ, _⟩ := cameralTwistedComparison hgood (pinnedDatumAction_weight pin eR ha) K F F'
  let ev : Cameral.Evaluation U Jc.toGrp := F'.evaluation φ
  have hroot : ev.IsRoot := F'.evaluation_isRoot φ
  have he := cameralRegularEvaluation k₀ R (pin.base.map eR) hg X₀.hom τ α U Jc.toGrp ev (.inr hroot)
  refine ⟨ev, hφ, hroot, he, ?_⟩
  obtain ⟨ι, _, hA, hq, ⟨e₀⟩⟩ := sectionSpace.of_split X₀ hsplit
  have hsm : Smooth J₀.X.hom := by
    have : IsZariskiLocalAtTarget @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget _
    exact Dilation.Equivariant.map_property hc.overBase (scalarTwist σc D)
      (scalarTwist (.ofGm E.baseAction) D) @Smooth C.smooth
  have haf : IsAffineHom J₀.X.hom := by
    have : IsZariskiLocalAtTarget @IsAffineHom.{u} := by
      set_option backward.isDefEq.respectTransparency false in infer_instance
    exact Dilation.Equivariant.map_property hc.overBase (scalarTwist σc D)
      (scalarTwist (.ofGm E.baseAction) D) @IsAffineHom C.affine
  refine ⟨_, e₀, hA, hq, hsm, haf, ?_⟩
  intro k _ _ b X _ _ hx q h A C' p rs a π σ P Z a₀ Δ₀
  have : Smooth X₀.hom := SmoothOfRelativeDimension.smooth 1 X₀.hom
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨hπ, l, hl, Y, m, V₁, hV, hmark⟩ :=
    @pointedStratumDefect.{u,v,w} k₀ _ X₀ _ _ _ I _ M N _ _ _ _ _ _ R _
      (pin.base.map eR) hg Θ _ _ τ α U _ E W P₀ hfP heP hsP s hs Jc σc hc D ev he hroot
      hsm haf _ hA hq e₀ k _ _ b X _ _ hx q h
  refine ⟨hπ, l, hl, Y, m, V₁, hV, ?_⟩
  intro x g
  obtain ⟨hstr, hlift, hS⟩ := hmark x
  refine ⟨hstr, hlift, ?_⟩
  intro S
  obtain ⟨δ, hδ, hL⟩ := hS S
  refine ⟨δ, hδ, ?_⟩
  intro r hr'
  obtain ⟨huniq, hpoint⟩ := hL r hr'
  refine ⟨huniq, ?_⟩
  intro L hmono Ω _ _ z b₀ n
  obtain ⟨hval, hlocal⟩ := hpoint L hmono Ω z
  refine ⟨hval, ?_⟩
  intro pz t Xz y r₀ pair
  obtain ⟨ht, A₁, Fr, hcomp'⟩ := hlocal
  refine ⟨ht, kostantRegularMark A₁ ht, A₁, Fr, ?_⟩
  intro ev₁ hev₁
  obtain ⟨G₁, hafG, hsmG, E', hE⟩ := hcomp'
  refine ⟨G₁, hafG, hsmG, E', ?_⟩
  intro I' _ _ b' C₁ Q j₁ ρ T
  obtain ⟨hd, hdef, hfactors⟩ := hE b'
  have tangent := fixedTorusTangent Ω b' ρ
  refine ⟨hd, hdef, hfactors, tangent.2, ?_, ?_⟩
  · let := latticeAction (cameralRepresentation α)
    intro hv
    have hf := (coinvariantFiniteness.{_,u,0} _ N (cameralRepresentation α) pair.2).1.mpr hv
    exact ⟨tangent.1 hf, fun hn => ((fixedTorusCoinvariants Ω b' _ hf).2 hn).2⟩
  intro hf hu
  have hframe := @componentFrameLevel.{u,v,w} k₀ _ X₀ _ _ _ I _ M N _ _ _ _ _ _ R _
    (pin.base.map eR) hg Θ _ _ τ α U _ E W P₀ hfP heP hsP s hs Jc σc hc D ev he
    hsm haf _ a₀ Ω _ _ b₀ y r₀ pair A₁ I' _ _ b' ht hf hu
  refine ⟨hframe.1, ?_⟩
  intro prem proper
  have prod : HasPicardDiscProduct X₀ t j₁ :=
    picardDiscProduct k₀ X₀ Ω t j₁
  have eq : n = Δ₀ Ω b₀ := hval
  rw [eq]
  exact (hframe.2 ev₁ hev₁ G₁ E' hd prod).2 prem proper

end Langlands.Ngo.Hitchin
