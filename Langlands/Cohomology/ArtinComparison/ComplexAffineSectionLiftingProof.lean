import Langlands.Analysis.SeveralComplex.CartanCube.Final
import Langlands.Cohomology.ArtinComparison.ComplexAffineSectionLifting
import Langlands.Cohomology.ArtinComparison.ComplexCartanPolydiscSectionLifting
import Langlands.Cohomology.ArtinComparison.ClosedImmersionModuleDirectImageReduction
import Langlands.Cohomology.ArtinComparison.ClosedImmersionVanishingGermsProof
import Langlands.Cohomology.ArtinComparison.ComplexModuleDirectImageComposition
import Langlands.Cohomology.ArtinComparison.ComplexModuleOpenRestriction
import Langlands.Cohomology.ArtinComparison.HolomorphicStructureCoherence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUnitSections
import StacksFrontier.AlgebraicGeometry.ClosedImmersion.DerivedPushforwardComparison
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic

/-! # Affine section lifting -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology
open Langlands.AlgebraicGeometry.PointTopology
open Stacks.SheafOfModules.TensorOver (isCoherent_iff)

namespace Langlands.Cohomology.ArtinComparison

private theorem surjective_sections_iff_of_square
    {Z : TopCat.{0}} {R : Sheaf (Opens.grothendieckTopology Z) RingCat.{0}}
    {A B C D : SheafOfModules.{0} R}
    (p : A ⟶ B) (q : C ⟶ D) (u : A ⟶ C) (v : B ⟶ D) (h : p ≫ v = u ≫ q)
    (W : Opens Z) (hu : Function.Bijective (u.val.app (op W)).hom)
    (hv : Function.Bijective (v.val.app (op W)).hom) :
    Function.Surjective (p.val.app (op W)).hom ↔
      Function.Surjective (q.val.app (op W)).hom := by
  have comm (a : A.val.obj (op W)) :
      (v.val.app (op W)) ((p.val.app (op W)) a) =
        (q.val.app (op W)) ((u.val.app (op W)) a) :=
    ConcreteCategory.congr_hom (congrArg (fun m : A ⟶ D => m.val.app (op W)) h) a
  constructor
  · intro hp d
    obtain ⟨b, hb⟩ := hv.2 d
    obtain ⟨a, ha⟩ := hp b
    exact ⟨_, (comm a).symm.trans ((congrArg (v.val.app (op W)).hom ha).trans hb)⟩
  · intro hq b
    obtain ⟨c, hc⟩ := hq ((v.val.app (op W)) b)
    obtain ⟨a, ha⟩ := hu.2 c
    refine ⟨a, hv.1 ?_⟩
    exact (comm a).trans ((congrArg (q.val.app (op W)).hom ha).trans hc)

private theorem surjective_analytic_sections_iff_of_openImmersion
    {T X : Over (Spec (.of ℂ))} (j : T ⟶ X) [IsOpenImmersion j.left]
    {G F : X.left.Modules} (p : G ⟶ F) (W : Opens (complexPoints X))
    (hW : W ≤ complexZariskiOpen X j.left.opensRange) :
    Function.Surjective (((complexModuleAnalytification X).map p).val.app (op W)).hom ↔
      Function.Surjective
        (((complexModuleAnalytification T).map ((Scheme.Modules.pullback j.left).map p)).val.app
          (op ((Opens.map (complexPointMap j)).obj W))).hom := by
  let a := complexModuleAnalytification X
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j.left
  let η := Functor.whiskerRight adj.unit a ≫
    Functor.whiskerLeft (Scheme.Modules.pullback j.left) (complexModuleDirectImageComparison j)
  have hη (M : X.left.Modules) :
      SectionsBijectiveOn (η.app M) (complexZariskiOpen X j.left.opensRange) :=
    (pullbackPushforwardAdjunction_unit_sectionsBijectiveOn j.left M).analytification.comp
      (complexModuleDirectImageComparison_app_sectionsBijectiveOn j _)
  exact surjective_sections_iff_of_square _ _ _ _ (η.naturality p) W
    (hη G W hW) (hη F W hW)

set_option backward.isDefEq.respectTransparency false in
private theorem isCoherent_analytification_of_smooth {P : Over (Spec (.of ℂ))}
    [Smooth P.hom] (M : P.left.Modules) [M.IsCoherent] :
    ((complexModuleAnalytification P).obj M).IsCoherent := by
  let A := complexRingedSpace P
  let N := (complexModuleAnalytification P).obj M
  have hM : M.IsFinitePresentation := isFinitePresentation_of_isCoherent M
  have hN : N.IsFinitePresentation :=
    @Stacks.SheafOfModules.modulePullback_isFinitePresentation _ _ (complexAnalytificationMap P) M hM
  have hUnit : (SheafOfModules.unit (structureSheafRing A)).IsCoherent :=
    isCoherent_complexHolomorphicStructure_of_smooth (R := P)
  have hTensor := @SheafOfModules.tensorSheaf_isCoherent_of_isFinitePresentation
    A N (SheafOfModules.unit (structureSheafRing A)) hN hUnit
  exact (isCoherent_iff N).2
    ((Stacks.SheafOfModules.coherentModules (complexHolomorphicRings P)).prop_of_iso
      (SheafOfModules.tensorSheafUnitRightIso A N) ((isCoherent_iff _).1 hTensor))

private theorem surjective_analytic_sections_of_closedImmersion
    {T P : Over (Spec (.of ℂ))} [IsReduced T.left] [LocallyOfFiniteType P.hom]
    (i : T ⟶ P) [IsClosedImmersion i.left] {G F : T.left.Modules} (p : G ⟶ F)
    [G.IsCoherent] [F.IsCoherent] (W : Opens (complexPoints P))
    (h : Function.Surjective
      (((complexModuleAnalytification P).map ((Scheme.Modules.pushforward i.left).map p)).val.app
        (op W)).hom) :
    Function.Surjective (((complexModuleAnalytification T).map p).val.app
      (op ((Opens.map (complexPointMap i)).obj W))).hom := by
  let η := complexModuleDirectImageComparison i
  have hη (M : T.left.Modules) [M.IsCoherent] : IsIso (η.app M) :=
    closedImmersionModuleDirectImageComparison_of_vanishingGerms
      closedImmersionVanishingGerms T P i inferInstance M inferInstance
  have := hη G
  have := hη F
  exact (surjective_sections_iff_of_square _ _ _ _ (η.naturality p) W
    (sectionsBijectiveOn_of_isIso (η.app G) W W le_rfl)
    (sectionsBijectiveOn_of_isIso (η.app F) W W le_rfl)).mp h

private theorem exists_complexAffinePolydisc_le {ι : Type} [Fintype ι]
    (c : complexPoints (complexAffineSpaceOfCoordinates ι))
    (W : Opens (complexPoints (complexAffineSpaceOfCoordinates ι)))
    (hc : c ∈ W) :
    ∃ r : ℝ, 0 < r ∧ complexAffinePolydisc ι c r ≤ W := by
  let e := complexAffineCoordinateHomeomorph ι
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (e.isOpenMap W W.isOpen) (e c)
    ⟨c, hc, rfl⟩
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := hball hx
  exact (e.injective he) ▸ hy

/-- Local lifting over affine source opens follows from Cartan section lifting on the
inverse image of a coordinate polydisc under an affine-space projection. -/
theorem complexAffineSectionLifting_of_cartanPolydisc
    (hCartan : ComplexCartanPolydiscSectionLiftingStatement) :
    ComplexAffineSectionLiftingStatement := by
  intro X Y _ _ _ _ f U hU G F p hG hF hp
  classical
  have : G.IsCoherent := hG
  have : F.IsCoherent := hF
  have : Epi p := hp
  let T := openOver ℂ X U
  let j : T ⟶ X := openOverι ℂ X U
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsReduced T.left := isReduced_of_isOpenImmersion j.left
  have : IsAffine T.left := hU
  have : LocallyOfFiniteType T.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  let r := Scheme.Modules.pullback j.left
  let q := r.map p
  have : (r.obj G).IsCoherent := isCoherent_pullback j.left G
  have : (r.obj F).IsCoherent := isCoherent_pullback j.left F
  have : r.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction j.left).isLeftAdjoint
  have : Epi q := Functor.map_epi r p
  have : IsAffine complexBasePoint.left := inferInstanceAs (IsAffine (Spec (.of ℂ)))
  obtain ⟨n, k₀, hk₀, hk⟩ := exists_isClosedImmersion_affineSpace Y.hom
  let ι := ULift (Fin n)
  let B := complexAffineSpaceOfCoordinates ι
  let k : Y ⟶ B := Over.homMk k₀ (by
    change k₀ ≫ ((AffineSpace.over ι complexBasePoint.left).hom ≫ 𝟙 _) = _
    rw [Category.comp_id]
    exact hk)
  have : IsClosedImmersion k.left := hk₀
  have : Smooth B.hom := by
    change Smooth ((𝔸(ι; Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫ 𝟙 _)
    rw [Category.comp_id]
    infer_instance
  have : LocallyOfFiniteType (j ≫ f ≫ k).left := by
    have : LocallyOfFiniteType ((j ≫ f ≫ k).left ≫ B.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp (j ≫ f ≫ k).left B.hom
  obtain ⟨m, i₀, hi₀, hi⟩ := exists_isClosedImmersion_affineSpace (j ≫ f ≫ k).left
  let κ := ULift (Fin m)
  let P := affineSpaceOver κ B
  let π := affineSpaceOverProj κ B
  let i : T ⟶ P := Over.homMk i₀ (by
    change i₀ ≫ π.left ≫ B.hom = T.hom
    rw [← Category.assoc, show i₀ ≫ π.left = (j ≫ f ≫ k).left from hi]
    exact Over.w _)
  have : IsClosedImmersion i.left := hi₀
  have hfac : i ≫ π = j ≫ f ≫ k := Over.OverMorphism.ext hi
  have : Smooth P.hom := inferInstanceAs (Smooth ((𝔸(κ; B.left) ↘ B.left) ≫ B.hom))
  have : LocallyOfFiniteType P.hom := inferInstanceAs (LocallyOfFiniteType P.hom)
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  let a := complexModuleAnalytification P
  let d := Scheme.Modules.pushforward i.left
  have : (a.obj (d.obj (r.obj G))).IsCoherent :=
    have := isCoherent_pushforward_of_isClosedImmersion i.left (r.obj G)
    isCoherent_analytification_of_smooth (d.obj (r.obj G))
  have : (a.obj (d.obj (r.obj F))).IsCoherent :=
    have := isCoherent_pushforward_of_isClosedImmersion i.left (r.obj F)
    isCoherent_analytification_of_smooth (d.obj (r.obj F))
  have : a.IsLeftAdjoint := (complexModuleAnalytificationAdjunction P).isLeftAdjoint
  have : Epi (d.map q) := Functor.map_epi d q
  have : Epi (a.map (d.map q)) := Functor.map_epi a (d.map q)
  change TopCat.Presheaf.IsLocallySurjective _
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro V s b hb
  have hkInd : IsInducing (complexPointMap k) := by
    let : TopologicalSpace (RingPoint ℂ Y ℂ) := schemePointTopology ℂ Y ℂ
    let : TopologicalSpace (RingPoint ℂ B ℂ) := schemePointTopology ℂ B ℂ
    exact (isClosedEmbedding_schemeClosedPointMap ℂ ℂ k).isInducing
  obtain ⟨O, hO, hpre⟩ := hkInd.isOpen_iff.mp V.isOpen
  let c := complexPointMap k b
  have hc : c ∈ (⟨O, hO⟩ : Opens (complexPoints B)) := by
    change b ∈ complexPointMap k ⁻¹' O
    rwa [hpre]
  obtain ⟨ρ, hρ, hΔ⟩ := exists_complexAffinePolydisc_le c ⟨O, hO⟩ hc
  let Δ := complexAffinePolydisc ι c ρ
  let V' := (Opens.map (complexPointMap k)).obj Δ
  have hb' : b ∈ V' := Metric.mem_ball_self hρ
  have hV' : V' ≤ V := by
    intro y hy
    change y ∈ (V : Set (complexPoints Y))
    rw [← hpre]
    exact hΔ hy
  let W := (Opens.map (complexPointMap π)).obj Δ
  let W' := (interPreimage (complexPointMap f) (complexZariskiOpen X U)).obj V'
  have hsurj := hCartan κ ι c ρ hρ (a.map (d.map q)) inferInstance inferInstance inferInstance
  have hsurj' := surjective_analytic_sections_of_closedImmersion i q W hsurj
  have hjRange : j.left.opensRange = U := U.opensRange_ι
  have heq : (Opens.map (complexPointMap i)).obj W =
      (Opens.map (complexPointMap j)).obj W' := by
    have hmap : complexPointMap i ≫ complexPointMap π =
        complexPointMap j ≫ complexPointMap f ≫ complexPointMap k := by
      rw [← complexPointMap_comp, hfac, complexPointMap_comp j, complexPointMap_comp f k]
    ext x
    have hx : complexPointMap j x ∈ complexZariskiOpen X U := by
      rw [← hjRange]
      change complexPointToScheme X (complexPointMap j x) ∈ j.left.opensRange
      rw [← TopCat.comp_app, complexPointToScheme_naturality, TopCat.comp_app]
      exact ⟨complexPointToScheme T x, rfl⟩
    change (complexPointMap i ≫ complexPointMap π) x ∈ Δ ↔
      complexPointMap j x ∈ complexZariskiOpen X U ∧
        (complexPointMap j ≫ complexPointMap f ≫ complexPointMap k) x ∈ Δ
    rw [hmap, and_iff_right hx]
  rw [heq] at hsurj'
  have hW' : W' ≤ complexZariskiOpen X j.left.opensRange := by
    rw [hjRange]
    exact inf_le_left
  have hsurj'' := (surjective_analytic_sections_iff_of_openImmersion j p W' hW').mpr hsurj'
  refine ⟨V', hV', ?_, hb'⟩
  exact hsurj'' _

/-- For an epimorphism of coherent algebraic modules, the induced map of presheaves
of analytic sections over an affine source open is locally surjective on the analytic target. -/
theorem complexAffineSectionLifting : ComplexAffineSectionLiftingStatement :=
  complexAffineSectionLifting_of_cartanPolydisc complexCartanPolydiscSectionLifting

end Langlands.Cohomology.ArtinComparison
