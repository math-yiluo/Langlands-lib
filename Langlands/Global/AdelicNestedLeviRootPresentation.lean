import Langlands.Global.AdelicNestedLeviStandardModel
import Langlands.GroupScheme.Rational.GenericMinimalParabolicProof
import Langlands.GroupScheme.Rational.StandardLeviFamilyRestriction
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof

/-! # The root presentation inside a standard Levi -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J) (j : t.P ⟶ fam.P L)
  (l : fam.M L ⟶ t.P)

local instance : IsAffineHom (fam.M J).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

omit [NumberField F] in
/-- The specified maximal torus of a standard Levi has the expected simple roots
and its standard parabolics and Levis are the ambient pullbacks. -/
theorem standardLeviTorusData :
    IsMaximalSplitTorus (fam.torus J) ∧ IsGenericCocharacter (fam.torus J) fam.ν ∧
    simpleRelativeRoots (fam.torus J) fam.ν = J.val ∧
    ∀ K : Set (characterLattice fam.T), K ⊆ J.val →
      standardParabolic (fam.torus J) fam.ν K =
        (standardParabolic fam.i fam.ν K).comap (fam.l J ≫ fam.p J) ∧
      standardLevi (fam.torus J) fam.ν K =
        (standardLevi fam.i fam.ν K).comap (fam.l J ≫ fam.p J) := by
  let hJ := fam.isCompatible J
  let r := fam.l J ≫ fam.p J
  let hrc := hJ.levi.isClosedSubgroup.comp hJ.parabolic.isClosedSubgroup
  let hrep : (standardLevi fam.i fam.ν J.val).IsRepresentedBy r :=
    ⟨hrc.mono_overHom, hJ.levi_eq⟩
  let i := standardLeviTorusFactor fam.i fam.ν J.val hrep
  have heq : i = fam.torus J := by
    apply hrc.isRepresentedBy_range.hom_ext
    exact (standardLeviTorusFactor_comp fam.i fam.ν J.val hrep).trans (fam.torus_comp J).symm
  have hi := fam.maximalSplit.isMaximalSplitTorus_standardLeviTorusFactor fam.i fam.ν
    J.val hrep hrc
  obtain ⟨hs, hg, hrest⟩ := standardLeviStandardFamilies dynamicLie standardCocharacter F G
    fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν fam.generic J.val J.property
    (fam.M J) hJ.levi.isConnectedReductive r hrep hrc
  change IsMaximalSplitTorus i at hi
  change simpleRelativeRoots i fam.ν = J.val at hs
  change IsGenericCocharacter i fam.ν at hg
  refine ⟨heq ▸ hi, heq ▸ hg, heq ▸ hs, fun K hK => ?_⟩
  obtain ⟨hP, hL, -⟩ := hrest K hK
  change standardParabolic i fam.ν K = _ at hP
  change standardLevi i fam.ν K = _ at hL
  exact ⟨heq ▸ hP, heq ▸ hL⟩

omit [NumberField F] in
set_option maxHeartbeats 1500000 in
/-- With the smaller standard Levi as its Levi, the inner parabolic uses the
factored ambient torus, the ambient generic cocharacter, the induced positive
system of the outer Levi, and the same smaller simple-root subset and
split-component factor. -/
def standardRootPresentation (hLJ : L ≤ J)
    (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J) (hl : l ≫ j = fam.l L)
    (hlR : IsRationalLeviSubgroup l) :
    ParabolicRootPresentation t.p l (fam.a L) := by
  refine ⟨⟨fam.T, fam.torus J, fam.ν, L.val, fam.f L⟩, ?_⟩
  let hL := fam.isCompatible L
  let hJ := fam.isCompatible J
  let gRed := hJ.levi.isConnectedReductive
  let r := fam.l J ≫ fam.p J
  let hr := hJ.levi.isClosedSubgroup.comp hJ.parabolic.isClosedSubgroup
  let : Mono r.hom.hom := hr.mono_overHom
  obtain ⟨hMax, hGen, hSimple, hNested⟩ := standardLeviTorusData (fam := fam) (J := J)
  have hLs : L.val ⊆ simpleRelativeRoots (fam.torus J) fam.ν := hSimple.symm ▸ hLJ
  obtain ⟨hP₀, hM₀⟩ := hNested L.val hLJ
  have hp : SubgroupFunctor.range t.p = standardParabolic (fam.torus J) fam.ν L.val := by
    rw [t.range_innerParabolic_eq j hj, hP₀, hL.parabolic_eq]
  have hcomp : (l ≫ t.p) ≫ r = fam.l L ≫ fam.p L := by
    rw [Category.assoc, ← hj, ← Category.assoc, hl]
  have hMle : SubgroupFunctor.range (fam.l L ≫ fam.p L) ≤ SubgroupFunctor.range r := by
    rw [← hcomp]
    exact SubgroupFunctor.range_comp_le _ _
  have hM : SubgroupFunctor.range (l ≫ t.p) =
      standardLevi (fam.torus J) fam.ν L.val := by
    rw [hM₀, ← hL.levi_eq]
    apply SubgroupFunctor.range_eq_comap_of_range_comp_eq_inf (l ≫ t.p) r
    rw [hcomp]
    exact SubgroupFunctor.ext fun X => (inf_eq_right.mpr (hMle X)).symm
  have hFactor : CommGroupScheme.groupHom (fam.f L) ≫ fam.torus J = fam.a L ≫ l ≫ t.p := by
    apply hr.isRepresentedBy_range.hom_ext
    simp only [Category.assoc, fam.torus_comp, ← hj, ← Category.assoc l j, hl]
    exact hL.factor_comp
  let i := fam.torus J
  let : Mono i.hom.hom.left := hMax.isSplitSubtorus.mono
  have hStd := standardCocharacter F (fam.M J) gRed fam.T i hMax fam.ν hGen
  obtain ⟨⟨ζ, hζ⟩, Hζ⟩ := hStd L.val hLs
  have hMinimalStd : IsStandardCocharacter i fam.ν ∅ fam.ν :=
    ⟨empty_subset _, fun α hα => False.elim hα, fun α hα _ =>
      (simpleRelativeRoots_subset_positive i fam.ν hα).2⟩
  have hMinEq := ((hStd ∅ (empty_subset _)).2 fam.ν hMinimalStd).1
  have hMinLe := ((standardParabolicOrder F (fam.M J) gRed fam.T i hMax fam.ν hGen).1
    ∅ L.val (empty_subset _) hLs).1.mp (empty_subset _)
  exact
    { parabolic := t.parabolic
      levi := hlR
      splitComponent := hL.splitComponent
      maximalSplit := hMax
      generic := hGen
      subset_simpleRoots := hLs
      parabolic_eq := hp
      levi_eq := hM
      factor_comp := hFactor
      minimal := genericMinimalParabolic F (fam.M J) gRed fam.T i hMax fam.ν hGen
      minimal_le := (hMinEq ▸ hMinLe).trans hp.ge
      realization := ⟨ζ, hζ, hp.trans (Hζ ζ hζ).1, hM.trans (Hζ ζ hζ).2.1⟩ }

/-- The actual standard root data supply a presentation for the inner parabolic. -/
def NestedLeviRootPresentationStatement : Prop :=
  L ≤ J → j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J → l ≫ j = fam.l L →
    IsRationalLeviSubgroup l →
    ∃ r : ParabolicRootPresentation t.p l (fam.a L),
      r.data = ⟨fam.T, fam.torus J, fam.ν, L.val, fam.f L⟩

omit [NumberField F] in
theorem nestedLeviRootPresentation : t.NestedLeviRootPresentationStatement j l := by
  intro hLJ hj hl hlR
  exact ⟨t.standardRootPresentation j l hLJ hj hl hlR, rfl⟩

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
